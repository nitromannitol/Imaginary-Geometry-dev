import IGBlueprint.Lib.N28_2ContactDefs
import IGBlueprint.Lib.N28_2BaseTop
import IGBlueprint.Lib.N28_1JordanGeom
import IGBlueprint.Lib.N28_1_NextExterior
import IGBlueprint.Lib.N27_5SeedPieces

/-! Node 28.2, `base_clear`: the two rides of a contact end in a clear pair with
first contact at the base of the loop, in one of countably many windows. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_2

open IGBlueprint IGBlueprint.Lib
open InteractingSLE.WangWu (jordanIn jordanOut)

namespace BaseClear

open IGBlueprint.Lib.N28_2.BaseTop

/-- The part of the second passage read along a piece of a ride. -/
theorem ride_image {a b : Passage} {k r s α β : ℝ} {f : ℝ → ℝ} (h : Rides a b k r s f)
    (hr : r ≤ α) (hαβ : α ≤ β) (hβ : β ≤ s) :
    Icc (f α) (f β) = f '' Icc α β ∧ b.pos '' Icc (f α) (f β) = a.pos '' Icc α β ∧
      ∀ v ∈ Icc (f α) (f β), v ∈ b.I ∧ b.fresh v := by
  have hsub : Icc α β ⊆ Icc r s := Icc_subset_Icc hr hβ
  have h1 : f '' Icc α β = Icc (f α) (f β) :=
    (h.2.2.2.1.mono hsub).image_Icc_of_monotoneOn hαβ (h.2.2.1.monotoneOn.mono hsub)
  refine ⟨h1.symm, ?_, fun v hv => ?_⟩
  · rw [← h1, image_image]
    exact image_congr fun x hx => (h.2.2.2.2.1 x (hsub hx)).2.2
  · rw [← h1] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    exact ⟨(h.2.2.2.2.1 x (hsub hx)).1, (h.2.2.2.2.1 x (hsub hx)).2.1⟩

/-- Up to a time of the ride, the second passage is its old part followed by the
ride. -/
theorem ride_split {a b : Passage} {k r s β : ℝ} {f : ℝ → ℝ} (h : Rides a b k r s f)
    (hrβ : r ≤ β) (hβ : β ≤ s) {v : ℝ} (hv : v ∈ b.I) (hvβ : v ≤ f β) :
    b.pos v ∈ b.earlier (f r) ∨ b.pos v ∈ a.pos '' Icc r β := by
  rcases le_or_gt v (f r) with h1 | h1
  · exact Or.inl (subset_closure ⟨v, ⟨hv, h1⟩, rfl⟩)
  · refine Or.inr ?_
    rw [← (ride_image h le_rfl hrβ hβ).2.1]
    exact ⟨v, ⟨h1.le, hvβ⟩, rfl⟩

theorem earlier_ride {a b : Passage} {k r s β : ℝ} {f : ℝ → ℝ} (h : Rides a b k r s f)
    (hrβ : r ≤ β) (hβ : β ≤ s) (hc : IsCompact (a.pos '' Icc r β)) :
    b.earlier (f β) ⊆ b.earlier (f r) ∪ a.pos '' Icc r β := by
  refine closure_minimal ?_ (isClosed_closure.union hc.isClosed)
  rintro _ ⟨v, ⟨hv, hvβ⟩, rfl⟩
  exact ride_split h hrβ hβ hv hvβ

end BaseClear

open BaseClear IGBlueprint.Lib.N28_2.BaseTop

section
variable {p : Seed} (hp : p.good) (hk : p.q < 4) (hc : p.ρ < avoid p.q) {F : Frame}
  (hv : F.valid p) {τ : PlaneRay → ℝ} (hτ : RecordStop p.rayLaw PlaneRay.past τ)

include hp hk hc hv hτ

set_option maxHeartbeats 1000000 in
/-- The two rides end in a clear pair with first contact at the base of the loop,
in one of countably many windows, and go past the contact in question. -/
theorem base_clear : ∃ W : ℕ → Window,
    (∀ n, W n ≤ F.V ∧ IsCompact (closure (points (W n))) ∧ IsConnected ((points (W n))ᶜ)) ∧
    ∀ᵐ x ∂entrance p, ∀ y, F.Regular p y → ∀ K : ContactData F p x y (τ x.1),
      ∃ (j : ℕ) (l r m n T : ℝ), N27_3.ClearPair (W j) K.b₀ K.b₁ l r m n ∧
        K.f₀ K.u ∈ Ioo l T ∧ T < r ∧ K.f₀ K.w < r ∧ K.f₁ (τ x.1) ∈ Ioo m n ∧ K.f₁ K.s < n ∧
        K.b₀.firstAt K.b₁ T (K.f₀ K.u) (K.f₁ (τ x.1)) := by
  obtain ⟨⟨w₀, ρ₀, hρ₀, hV⟩, hOV, -, hlz, ⟨N, hON, hN⟩, -⟩ := hv
  set z₀ : ℂ := w₀ + (ρ₀ : ℂ) with hz₀d
  have hz₀ : z₀ ∉ ball w₀ ρ₀ := by
    rw [mem_ball, dist_eq_norm, hz₀d, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg hρ₀.le]
    exact lt_irrefl _
  obtain ⟨e, he⟩ := exists_surjective_nat (Finset (ℚ × ℚ × ℚ))
  let σ : ℕ → Finset (ℚ × ℚ × ℚ) := fun n => if hull (e n) ⊆ ball w₀ ρ₀ then e n else ∅
  have hσ : ∀ n, hull (σ n) ⊆ ball w₀ ρ₀ := by
    intro n
    simp only [σ]
    split_ifs with h
    · exact h
    · simp [hull]
  let W : ℕ → Window := fun n => ⟨filled (hull (σ n)) z₀, isOpen_filled _ _⟩
  have hWsub : ∀ n, filled (hull (σ n)) z₀ ⊆ ball w₀ ρ₀ := fun n =>
    filled_subset hρ₀ (hσ n) hz₀
  have hcover : ∀ (K : Set ℂ) (p' q : ℂ), IsCompact K → K ⊆ ball w₀ ρ₀ →
      p' ∈ connectedComponentIn Kᶜ z₀ → q ∈ connectedComponentIn Kᶜ z₀ →
      ∃ n, K ⊆ points (W n) ∧ p' ∉ points (W n) ∧ q ∉ points (W n) := by
    intro K p' q hK hKr h1 h2
    obtain ⟨s, hs, h3, h4, h5⟩ := exists_hull hK hKr hz₀ h1 h2
    obtain ⟨n, hn⟩ := he s
    have : σ n = s := by simp only [σ, hn, if_pos hs]
    refine ⟨n, ?_⟩
    change K ⊆ filled (hull (σ n)) z₀ ∧ p' ∉ filled (hull (σ n)) z₀ ∧ q ∉ filled (hull (σ n)) z₀
    rw [this]
    exact ⟨h3, h4, h5⟩
  refine ⟨W, fun n => ⟨?_, ?_, ?_⟩, ?_⟩
  · intro z hz
    have : z ∈ points F.V := by rw [hV]; exact hWsub n hz
    exact this
  · exact (isBounded_ball.subset (hWsub n)).isCompact_closure
  · exact isConnected_compl_filled fun h => hz₀ (hσ n h)
  have hEnt : ∀ᵐ q ∂entrance p, q.1.canonical := (N24_5.isEntrance hp).2.2.1
  filter_upwards [plane_reg hp hk, hEnt] with x hreg hcan
  have hg : x.1.generated := fun T => (hcan.2 T).1
  set t := τ x.1 with ht
  set η := x.1.η with hη
  intro y hy K
  have hηc : Continuous η := hreg.cont
  have hcu : K.c < K.u := K.before.1
  have hcl : x.1.closes K.u t := K.before.2.1
  have hinj : InjOn η (Ico K.c t) := K.before.2.2
  obtain ⟨hut, hηut, hinjC, h0C, h0U, hdom⟩ := hcl
  rw [← hη] at hηut hinjC h0C h0U hdom
  set C := η '' Icc K.u t with hCd
  have hC : LQGMetric.JordanMap.IsJordanCurve C :=
    N30_1RayLoops.isJordanCurve_image_loop hut hηc.continuousOn hinjC hηut
  have hwu := K.w_mem
  have ⟨hau, hua⟩ := K.ha
  have ⟨hdb, hbt⟩ := K.hb
  have ⟨hts, hsS⟩ := K.hs
  have hud := K.hud
  have hdt := K.hdt
  have hca : K.c < K.a := hau
  -- the sides of the loop
  have h0J : (0 : ℂ) ∈ jordanIn C :=
    InteractingSLE.Foundations.ThetaCurve.mem_jordanIn_of_not_mem_jordanOut h0C
      fun h => h0U (N30_1RayLoops.pt_mem_unboundedComp_of_jordanOut hC h)
  have hpast : ∀ v ∈ Ico K.c K.u, η v ∈ jordanIn C := by
    intro v hv
    have hvt : v < t := hv.2.trans hut
    have hvC : η v ∉ C := by
      rintro ⟨z, hz, h⟩
      rcases hz.2.lt_or_eq with hzt | hzt
      · have := hinj ⟨hcu.le.trans hz.1, hzt⟩ ⟨hv.1, hvt⟩ h
        linarith [hz.1, hv.2]
      · have := hinj ⟨hcu.le, hut⟩ ⟨hv.1, hvt⟩ (hηut.trans (hzt ▸ h))
        linarith [hv.2]
    refine InteractingSLE.Foundations.ThetaCurve.mem_jordanIn_of_not_mem_jordanOut hvC
      fun h => ?_
    have h1 := N30_1RayLoops.pt_mem_unboundedComp_of_jordanOut hC h
    rw [← hdom] at h1
    exact N21_3.unboundedComp_subset _ h1
      (mem_image_of_mem pt (Or.inr ⟨v, hvt.le, rfl⟩))
  have hfut : ∀ v, t ≤ v → η v ∉ jordanIn C := fun v hv =>
    N28_1NextExterior.future_avoids_old_inside hg hv hC hdom
  have hCJ : ∀ v ∈ Icc K.u t, η v ∉ jordanIn C := fun v hv h => h.1 ⟨v, hv, rfl⟩
  have hne : ∀ v ∈ Ico K.c t, ∀ z ∈ Icc K.c t, η v = η z → v = z ∨ (v = K.u ∧ z = t) := by
    intro v hv z hz h
    rcases hz.2.lt_or_eq with hzt | hzt
    · exact Or.inl (hinj hv ⟨hz.1, hzt⟩ h)
    · refine Or.inr ⟨hinj hv ⟨hcu.le, hut⟩ ?_, hzt⟩
      rw [h, hzt, hηut]
  -- the times
  set a' := (K.a + K.u) / 2 with ha'
  set l' := (a' + K.u) / 2 with hl'
  set r' := (K.w + K.d) / 2 with hr'
  set u' := (K.u + r') / 2 with hu'
  set m' := (K.b + t) / 2 with hm'
  set y' := (K.b + m') / 2 with hy'
  have t1 : K.a < a' := by linarith
  have t2 : a' < l' := by linarith
  have t3 : l' < K.u := by linarith
  have t4 : K.w < r' := by linarith [hwu.2]
  have t5 : r' < K.d := by linarith [hwu.2]
  have t6 : K.u < u' := by linarith [hwu.1]
  have t7 : u' < r' := by linarith [hwu.1]
  have t8 : K.b < y' := by linarith
  have t9 : y' < m' := by linarith
  have t10 : m' < t := by linarith
  -- the compact core
  set K₀ := η '' (Icc l' r' ∪ Icc m' K.s) with hK₀
  have hK₀c : IsCompact K₀ := (isCompact_Icc.union isCompact_Icc).image hηc
  have hK₀O : K₀ ⊆ points F.O := by
    rintro _ ⟨v, hv | hv, rfl⟩
    · exact K.inO (Or.inl ⟨by linarith [hv.1], by linarith [hv.2]⟩)
    · exact K.inO (Or.inr ⟨by linarith [hv.1], by linarith [hv.2]⟩)
  have hOV' : points F.O ⊆ ball w₀ ρ₀ := hV ▸ subset_closure.trans hOV.2
  have h0O : (0 : ℂ) ∉ points F.O := by
    intro h
    have := hN.2 0 (hON.2 (subset_closure h))
    rw [hlz, sub_zero] at this
    exact Complex.exp_ne_zero _ this
  have h0K : (0 : ℂ) ∉ K₀ := fun h => h0O (hK₀O h)
  -- the origin is outside the core
  have h0z : (0 : ℂ) ∈ connectedComponentIn K₀ᶜ z₀ := by
    have hρ0 : (ρ₀ : ℂ) ≠ 0 := by exact_mod_cast hρ₀.ne'
    have hsl : ∀ z ∈ K₀, 1 - (z - w₀) / (ρ₀ : ℂ) ∈ Complex.slitPlane := by
      intro z hz
      refine Or.inl ?_
      have h1 : ‖(z - w₀) / (ρ₀ : ℂ)‖ < 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ₀.le, div_lt_one hρ₀,
          ← dist_eq_norm]
        exact hOV' (hK₀O hz)
      have h2 := (Complex.re_le_norm ((z - w₀) / (ρ₀ : ℂ))).trans_lt h1
      rw [Complex.sub_re, Complex.one_re]; linarith
    let lg : ℂ → ℂ := fun z =>
      Complex.log (ρ₀ : ℂ) + (Real.pi : ℂ) * Complex.I + Complex.log (1 - (z - w₀) / (ρ₀ : ℂ))
    have hlg : ContinuousOn lg K₀ :=
      continuousOn_const.add (ContinuousOn.clog (by fun_prop) hsl)
    have hlge : ∀ z ∈ K₀, Complex.exp (lg z) = z - z₀ := by
      intro z hz
      simp only [lg]
      rw [Complex.exp_add, Complex.exp_add, Complex.exp_log hρ0, Complex.exp_pi_mul_I,
        Complex.exp_log (Complex.slitPlane_ne_zero (hsl z hz)), hz₀d]
      field_simp
      ring
    have hlog : ContinuousOn F.l.log K₀ := hN.1.continuousOn.mono
      (hK₀O.trans (subset_closure.trans hON.2))
    have h1 : z₀ ∈ connectedComponentIn K₀ᶜ 0 := by
      refine same_comp_of_log (g := fun z => F.l.log z - lg z) hK₀c h0K
        (fun h => hz₀ (hOV' (hK₀O h))) (hlog.sub hlg) fun z hz => ?_
      rw [Complex.exp_sub, hlge z hz, hN.2 z (hON.2 (subset_closure (hK₀O hz))), hlz]
    rw [← connectedComponentIn_eq h1]
    exact mem_connectedComponentIn h0K
  have hzc : connectedComponentIn K₀ᶜ z₀ = connectedComponentIn K₀ᶜ 0 :=
    connectedComponentIn_eq h0z
  set B := η '' Icc l' K.u with hB
  have hBK : B ⊆ K₀ := image_mono fun v hv => Or.inl ⟨hv.1, by linarith [hv.2]⟩
  have hK0J : ∀ z ∈ K₀, z ∈ jordanIn C → z ∈ B := by
    rintro _ ⟨v, hv | hv, rfl⟩ hJ
    · rcases le_or_gt v K.u with h | h
      · exact ⟨v, ⟨hv.1, h⟩, rfl⟩
      · exact absurd hJ (hCJ v ⟨h.le, by linarith [hv.2]⟩)
    · rcases le_or_gt v t with h | h
      · exact absurd hJ (hCJ v ⟨by linarith [hv.1], h⟩)
      · exact absurd hJ (hfut v h.le)
  have hinK : ∀ z ∈ jordanIn C, z ∉ K₀ → z ∈ connectedComponentIn K₀ᶜ 0 := by
    intro z hzJ hzK
    have h1 := same_comp_slit hC (η := η) (a := l') (b := K.u) t3.le hηc.continuousOn
      (hinj.mono (show Icc l' K.u ⊆ Ico K.c t from
        fun v hv => ⟨by linarith [hv.1], hv.2.trans_lt hut⟩))
      ⟨K.u, left_mem_Icc.2 hut.le, rfl⟩
      (fun v hv => hpast v ⟨by linarith [hv.1], hv.2⟩) (x := 0) (y := z)
      ⟨h0J, fun h => h0K (hBK h)⟩ ⟨hzJ, fun h => hzK (hBK h)⟩
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (show (0 : ℂ) ∈ jordanIn C \ B from
        ⟨h0J, fun h => h0K (hBK h)⟩))
      (show connectedComponentIn (jordanIn C \ B) 0 ⊆ K₀ᶜ from fun v hv hvK => by
        have h2 := connectedComponentIn_subset _ _ hv
        exact h2.2 (hK0J v hvK h2.1)) h1
  -- the two points to be left out
  have ha'J : η a' ∈ jordanIn C := hpast a' ⟨by linarith, by linarith⟩
  have ha'K : η a' ∉ K₀ := by
    rintro ⟨v, hv | hv, h⟩
    · have := hinj ⟨by linarith [hv.1], by linarith [hv.2]⟩ ⟨by linarith, by linarith⟩ h
      linarith [hv.1]
    · rcases le_or_gt v t with h' | h'
      · rcases hne a' ⟨by linarith, by linarith⟩ v ⟨by linarith [hv.1], h'⟩ h.symm with
          h1 | ⟨h1, -⟩
        · linarith [hv.1]
        · linarith
      · exact hfut v h'.le (h.symm ▸ ha'J)
  have hy'C : η y' ∈ C := ⟨y', ⟨by linarith, by linarith⟩, rfl⟩
  have hy'K : η y' ∉ K₀ := by
    rintro ⟨v, hv | hv, h⟩
    · have := hinj ⟨by linarith [hv.1], by linarith [hv.2]⟩ ⟨by linarith, by linarith⟩ h
      linarith [hv.2]
    · rcases le_or_gt v t with h' | h'
      · rcases hne y' ⟨by linarith, by linarith⟩ v ⟨by linarith [hv.1], h'⟩ h.symm with
          h1 | ⟨h1, -⟩
        · linarith [hv.1]
        · linarith
      · obtain ⟨z, hz, hzv⟩ := K.returns v ⟨h', by linarith [hv.2]⟩
          (by rw [← hη, ← hCd, h]; exact hy'C)
        rw [← hη] at hzv
        have := hinj ⟨by linarith [hz.1], by linarith [hz.2]⟩ ⟨by linarith, by linarith⟩
          (hzv.trans h)
        linarith [hz.2]
  have haz : η a' ∈ connectedComponentIn K₀ᶜ z₀ := hzc ▸ hinK _ ha'J ha'K
  have hyz : η y' ∈ connectedComponentIn K₀ᶜ z₀ := by
    rw [hzc]
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hK₀c.isClosed.isOpen_compl _ hy'K
    have hcl' : η y' ∈ closure (jordanIn C) := by
      rw [InteractingSLE.WangWu.closure_jordanIn hC]; exact Or.inr hy'C
    obtain ⟨z, hzJ, hzd⟩ := Metric.mem_closure_iff.1 hcl' ε hε
    have hzb : z ∈ ball (η y') ε := by rwa [mem_ball, dist_comm]
    rw [connectedComponentIn_eq (hinK z hzJ (hball hzb))]
    exact (convex_ball _ _).isPreconnected.subset_connectedComponentIn hzb hball
      (mem_ball_self hε)
  -- the rides
  have hA : K.A.pos = η := (hreg.strand K.i (F.m 0)).2.1
  have hB' : K.B.pos = η := (hreg.strand K.i (F.m 1)).2.1
  have R₀ : Rides K.A K.b₀ p.q K.a K.d K.f₀ := K.ride₀
  have R₁ : Rides K.B K.b₁ p.q K.b K.s K.f₁ := K.ride₁
  have m₀ := R₀.2.2.1
  have m₁ := R₁.2.2.1
  have P₀ : ∀ v ∈ Icc K.a K.d, K.f₀ v ∈ K.b₀.I ∧ K.b₀.fresh (K.f₀ v) ∧
      K.b₀.pos (K.f₀ v) = η v := fun v hv => by
    have := R₀.2.2.2.2.1 v hv
    rwa [hA] at this
  have P₁ : ∀ v ∈ Icc K.b K.s, K.f₁ v ∈ K.b₁.I ∧ K.b₁.fresh (K.f₁ v) ∧
      K.b₁.pos (K.f₁ v) = η v := fun v hv => by
    have := R₁.2.2.2.2.1 v hv
    rwa [hB'] at this
  have far₀ : Disjoint (K.b₀.earlier (K.f₀ K.a)) (η '' Icc K.b K.S) := K.far₀
  have far₁ : Disjoint (K.b₁.earlier (K.f₁ K.b)) (η '' Icc K.a K.d) := K.far₁
  have far : Disjoint (K.b₀.earlier (K.f₀ K.a)) (K.b₁.earlier (K.f₁ K.b)) := K.far
  have hl'I : l' ∈ Icc K.a K.d := ⟨by linarith, by linarith⟩
  have hr'I : r' ∈ Icc K.a K.d := ⟨by linarith [hwu.1], t5.le⟩
  have hu'I : u' ∈ Icc K.a K.d := ⟨by linarith, by linarith⟩
  have ha'I : a' ∈ Icc K.a K.d := ⟨t1.le, by linarith⟩
  have hm'I : m' ∈ Icc K.b K.s := ⟨by linarith, by linarith⟩
  have hy'I : y' ∈ Icc K.b K.s := ⟨t8.le, by linarith⟩
  have htI : t ∈ Icc K.b K.s := K.t_mem'
  have hsI : K.s ∈ Icc K.b K.s := K.s_mem'
  have huI : K.u ∈ Icc K.a K.d := K.u_mem'
  have E₀ : K.b₀.earlier (K.f₀ l') ⊆ K.b₀.earlier (K.f₀ K.a) ∪ η '' Icc K.a l' := by
    have := earlier_ride R₀ hl'I.1 hl'I.2 (hA ▸ isCompact_Icc.image hηc)
    rwa [hA] at this
  have E₁ : K.b₁.earlier (K.f₁ m') ⊆ K.b₁.earlier (K.f₁ K.b) ∪ η '' Icc K.b m' := by
    have := earlier_ride R₁ hm'I.1 hm'I.2 (hB' ▸ isCompact_Icc.image hηc)
    rwa [hB'] at this
  have I₀ := ride_image R₀ hl'I.1 (show l' ≤ r' by linarith) hr'I.2
  have I₁ := ride_image R₁ hm'I.1 hm'I.2 le_rfl
  rw [hA] at I₀
  rw [hB'] at I₁
  have hs_far : η K.s ∉ K.b₀.earlier (K.f₀ l') := by
    intro h
    rcases E₀ h with h | ⟨v, hv, hvs⟩
    · exact disjoint_left.1 far₀ h ⟨K.s, ⟨hsI.1, hsS.le⟩, rfl⟩
    · exact hfut K.s hts (hvs ▸ hpast v ⟨by linarith [hv.1], by linarith [hv.2]⟩)
  -- paths to the two points, then a short end of the second ray
  obtain ⟨La, hLac, hLap, hzLa, haLa, hLaK⟩ := exists_compact_path hK₀c.isClosed haz
  obtain ⟨Ly, hLyc, hLyp, hzLy, hyLy, hLyK⟩ := exists_compact_path hK₀c.isClosed hyz
  set O' : Set ℂ := points F.V ∩ (La ∪ Ly ∪ K.b₀.earlier (K.f₀ l'))ᶜ with hO'
  have hE : IsClosed (K.b₀.earlier (K.f₀ l')) := isClosed_closure
  have hO'o : IsOpen O' := F.V.isOpen.inter
    ((hLac.isClosed.union hLyc.isClosed).union hE).isOpen_compl
  have hsK : η K.s ∈ K₀ := ⟨K.s, Or.inr ⟨by linarith [hsI.1], le_rfl⟩, rfl⟩
  have hsO : K.b₁.pos (K.f₁ K.s) ∈ O' := by
    rw [(P₁ K.s hsI).2.2]
    refine ⟨?_, ?_⟩
    · rw [hV]; exact hOV' (hK₀O hsK)
    · rintro ((h | h) | h)
      · exact disjoint_left.1 hLaK h hsK
      · exact disjoint_left.1 hLyK h hsK
      · exact hs_far h
  obtain ⟨α, β, r, q, hαr, hrt, hsq, hqβ, hfr, hcont, -, hmaps⟩ :=
    N27_5.exists_fresh_window (P₁ K.s hsI).2.1 hO'o hsO
  have hαs : α < K.f₁ K.s := hαr.trans hrt
  set n : ℝ := (q : ℝ) with hn
  have hsub : Icc (K.f₁ K.s) n ⊆ Icc α β := Icc_subset_Icc hαs.le hqβ.le
  set K₁ := K.b₁.pos '' Icc (K.f₁ K.s) n with hK₁
  have hK₁c : IsCompact K₁ := isCompact_Icc.image_of_continuousOn (hcont.mono hsub)
  have hK₁O : K₁ ⊆ O' := image_subset_iff.2 fun v hv => hmaps (hsub hv)
  obtain ⟨j, hKW, haW, hyW⟩ := hcover (K₀ ∪ K₁) (η a') (η y') (hK₀c.union hK₁c)
    (union_subset (hK₀O.trans hOV') fun z hz => hV ▸ (hK₁O hz).1)
    (hLap.subset_connectedComponentIn hzLa (show La ⊆ (K₀ ∪ K₁)ᶜ from fun z hz h => by
      rcases h with h | h
      · exact disjoint_left.1 hLaK hz h
      · exact (hK₁O h).2 (Or.inl (Or.inl hz))) haLa)
    (hLyp.subset_connectedComponentIn hzLy (show Ly ⊆ (K₀ ∪ K₁)ᶜ from fun z hz h => by
      rcases h with h | h
      · exact disjoint_left.1 hLyK hz h
      · exact (hK₁O h).2 (Or.inl (Or.inr hz))) hyLy)
  -- the clear pair
  have hlr : K.f₀ l' < K.f₀ r' := m₀ hl'I hr'I (by linarith)
  have hms : K.f₁ m' < K.f₁ K.s := m₁ hm'I hsI (by linarith)
  have hmn : K.f₁ m' < n := hms.trans hsq
  have hsplit : ∀ v ∈ Icc (K.f₁ m') n, v ∈ Icc (K.f₁ m') (K.f₁ K.s) ∨ v ∈ Icc (K.f₁ K.s) n :=
    fun v hv => (le_total v (K.f₁ K.s)).imp (fun h => ⟨hv.1, h⟩) (fun h => ⟨h, hv.2⟩)
  have pos₀ : K.b₀.pos '' Icc (K.f₀ l') (K.f₀ r') = η '' Icc l' r' := I₀.2.1
  have hη₁ : ∀ v ∈ Icc (K.f₁ m') (K.f₁ K.s), ∃ z ∈ Icc m' K.s, K.b₁.pos v = η z := by
    intro v hv
    have : K.b₁.pos v ∈ η '' Icc m' K.s := I₁.2.1 ▸ mem_image_of_mem _ hv
    obtain ⟨z, hz, h⟩ := this
    exact ⟨z, hz, h.symm⟩
  have clear₀ : N27_3.ClearArm (W j) K.b₀ (K.f₀ l') (K.f₀ r') := by
    refine ⟨⟨hlr, fun v hv => (I₀.2.2 v hv).1, fun v hv => (I₀.2.2 v hv).2⟩, fun v hv => ?_,
      K.f₀ a', (P₀ a' ha'I).1, m₀ ha'I hl'I t2, ?_⟩
    · have : K.b₀.pos v ∈ η '' Icc l' r' := pos₀ ▸ mem_image_of_mem _ hv
      obtain ⟨z, hz, h⟩ := this
      exact hKW (Or.inl ⟨z, Or.inl hz, h⟩)
    · rw [(P₀ a' ha'I).2.2]; exact haW
  have clear₁ : N27_3.ClearArm (W j) K.b₁ (K.f₁ m') n := by
    have hfresh : ∀ v ∈ Icc (K.f₁ m') n, v ∈ K.b₁.I ∧ K.b₁.fresh v := by
      intro v hv
      rcases hsplit v hv with h | h
      · exact I₁.2.2 v h
      · exact ⟨hfr.2.1 (hsub h), hfr.2.2 v (hsub h)⟩
    refine ⟨⟨hmn, fun v hv => (hfresh v hv).1, fun v hv => (hfresh v hv).2⟩, fun v hv => ?_,
      K.f₁ y', (P₁ y' hy'I).1, m₁ hy'I hm'I t9, ?_⟩
    · rcases hsplit v hv with h | h
      · obtain ⟨z, hz, h'⟩ := hη₁ v h
        exact hKW (Or.inl ⟨z, Or.inr hz, h'.symm⟩)
      · exact hKW (Or.inr ⟨v, h, rfl⟩)
    · rw [(P₁ y' hy'I).2.2]; exact hyW
  have dis₀ : Disjoint (K.b₀.pos '' Icc (K.f₀ l') (K.f₀ r')) (K.b₁.earlier (K.f₁ m')) := by
    rw [pos₀, disjoint_left]
    rintro _ ⟨v, hv, rfl⟩ h
    rcases E₁ h with h | ⟨z, hz, hzv⟩
    · exact disjoint_left.1 far₁ h ⟨v, ⟨by linarith [hv.1], by linarith [hv.2]⟩, rfl⟩
    · have := hinj ⟨by linarith [hz.1], by linarith [hz.2]⟩
        ⟨by linarith [hv.1], by linarith [hv.2]⟩ hzv
      linarith [hz.1, hv.2]
  have dis₁ : Disjoint (K.b₁.pos '' Icc (K.f₁ m') n) (K.b₀.earlier (K.f₀ l')) := by
    rw [disjoint_left]
    rintro _ ⟨v, hv, rfl⟩ h
    rcases hsplit v hv with hv' | hv'
    · obtain ⟨z, hz, hzv⟩ := hη₁ v hv'
      rw [hzv] at h
      rcases E₀ h with h | ⟨z', hz', hz'z⟩
      · exact disjoint_left.1 far₀ h ⟨z, ⟨by linarith [hz.1], by linarith [hz.2]⟩, rfl⟩
      · have hz'J : η z' ∈ jordanIn C := hpast z' ⟨by linarith [hz'.1], by linarith [hz'.2]⟩
        rcases le_or_gt z t with hzt | hzt
        · rcases hne z' ⟨by linarith [hz'.1], by linarith [hz'.2]⟩ z
            ⟨by linarith [hz.1], hzt⟩ hz'z with h1 | ⟨h1, -⟩
          · linarith [hz.1, hz'.2]
          · linarith [hz'.2]
        · exact hfut z hzt.le (hz'z ▸ hz'J)
    · exact (hK₁O ⟨v, hv', rfl⟩).2 (Or.inr h)
  -- the first contact
  have hfu : K.f₀ K.u < K.f₀ u' := m₀ huI hu'I t6
  have hat : K.f₁ t ≤ K.f₁ K.s := K.f₁_le
  have first : K.b₀.firstAt K.b₁ (K.f₀ u') (K.f₀ K.u) (K.f₁ t) := by
    have I₂ := ride_image R₀ le_rfl hu'I.1 hu'I.2
    rw [hA] at I₂
    refine ⟨(P₀ u' hu'I).1, hfu, ?_, (P₁ t htI).2.1, ?_, ?_⟩
    · refine ⟨(hy K.i₀).1.loc _ (P₀ K.u huI).1, ⟨(P₀ K.u huI).1, hfu.le⟩, fun M hM h => ?_⟩
      rw [(P₀ K.u huI).2.2] at h
      have hK : IsCompact (K.b₀.pos '' (Icc (K.f₀ K.a) (K.f₀ u') \ interior M)) := by
        refine (isCompact_Icc.diff isOpen_interior).image_of_continuousOn
          ((hy K.i₀).1.cont.mono fun v hv => ?_)
        exact (I₂.2.2 v hv.1).1
      have hsubset : closure (K.b₀.pos '' ((K.b₀.I ∩ Iic (K.f₀ u')) \ M)) ⊆
          K.b₀.earlier (K.f₀ K.a) ∪ K.b₀.pos '' (Icc (K.f₀ K.a) (K.f₀ u') \ interior M) := by
        refine closure_minimal ?_ (isClosed_closure.union hK.isClosed)
        rintro _ ⟨v, ⟨⟨hvI, hvT⟩, hvM⟩, rfl⟩
        rcases le_or_gt v (K.f₀ K.a) with h1 | h1
        · exact Or.inl (subset_closure ⟨v, ⟨hvI, h1⟩, rfl⟩)
        · exact Or.inr ⟨v, ⟨⟨h1.le, hvT⟩, fun h => hvM (interior_subset h)⟩, rfl⟩
      rcases hsubset h with h | ⟨v, ⟨hv, hvM⟩, hvu⟩
      · refine disjoint_left.1 far₀ h ⟨t, ⟨htI.1, by linarith⟩, hηut.symm⟩
      · rw [I₂.1] at hv
        obtain ⟨z, hz, rfl⟩ := hv
        rw [(P₀ z ⟨hz.1, hz.2.trans hu'I.2⟩).2.2] at hvu
        have := hinj ⟨by linarith [hz.1], by linarith [hz.2]⟩ ⟨hcu.le, hut⟩ hvu
        subst this
        exact hvM (mem_interior_iff_mem_nhds.2 hM)
    · rw [(P₀ K.u huI).2.2, (P₁ t htI).2.2]
      exact hηut
    · rw [disjoint_left]
      rintro _ ⟨v, ⟨hvI, hvt⟩, rfl⟩ ⟨z, ⟨hzI, hzT⟩, hzv⟩
      have h1 : K.b₁.pos v ∈ K.b₁.earlier (K.f₁ K.b) ∨ ∃ c ∈ Ico K.b t, K.b₁.pos v = η c := by
        rcases le_or_gt v (K.f₁ K.b) with h1 | h1
        · exact Or.inl (subset_closure ⟨v, ⟨hvI, h1⟩, rfl⟩)
        · have I₃ := ride_image R₁ le_rfl htI.1 htI.2
          have hv3 : v ∈ Icc (K.f₁ K.b) (K.f₁ t) := ⟨h1.le, (mem_Iio.1 hvt).le⟩
          rw [I₃.1] at hv3
          obtain ⟨c, hc', rfl⟩ := hv3
          refine Or.inr ⟨c, ⟨hc'.1, hc'.2.lt_of_ne fun h => ?_⟩,
            (P₁ c ⟨hc'.1, hc'.2.trans htI.2⟩).2.2⟩
          exact (mem_Iio.1 hvt).ne (by rw [h])
      have h2 : K.b₀.pos z ∈ K.b₀.earlier (K.f₀ K.a) ∨ K.b₀.pos z ∈ η '' Icc K.a u' := by
        have := ride_split R₀ hu'I.1 hu'I.2 hzI hzT
        rwa [hA] at this
      rcases h1 with h1 | ⟨c, hc', h1⟩
      · rcases h2 with h2 | ⟨c', hc'', h2⟩
        · exact disjoint_left.1 far (hzv ▸ h2) h1
        · exact disjoint_left.1 far₁ h1
            ⟨c', ⟨hc''.1, hc''.2.trans hu'I.2⟩, h2.trans hzv⟩
      · rcases h2 with h2 | ⟨c', hc'', h2⟩
        · exact disjoint_left.1 far₀ h2
            ⟨c, ⟨hc'.1, by linarith [hc'.2]⟩, h1.symm.trans hzv.symm⟩
        · have := hinj ⟨by linarith [hc''.1], by linarith [hc''.2]⟩
            ⟨by linarith [hc'.1], hc'.2⟩ (h2.trans (hzv.trans h1))
          linarith [hc''.2, hc'.1]
  refine ⟨j, K.f₀ l', K.f₀ r', K.f₁ m', n, K.f₀ u', ⟨clear₀, clear₁, dis₀, dis₁⟩,
    ⟨m₀ hl'I huI t3, hfu⟩, m₀ hu'I hr'I t7, m₀ K.w_mem' hr'I t4,
    ⟨m₁ hm'I htI t10, hat.trans_lt hsq⟩, hsq, first⟩

end

end IGBlueprint.Lib.N28_2
