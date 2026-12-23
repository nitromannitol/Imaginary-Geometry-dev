import IGBlueprint.Lib.N53_3FinMeK
import IGBlueprint.Lib.N53_3FinMeC

/-!
# Node 53.3, `MeasStep`: the two marks as countable conditions

`seen_iff`, `vis_iff`: a point is in the lifted past, or in the past in the plane, by its distances to rational times. `v_iff`, `w_iff`: the lower events
of the two marks.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal Classical

namespace IGBlueprint.Lib.N53_3Fin.Me

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N53_1Fin (ck Phy phy phy_closed phy_cont)
open IGBlueprint.Lib.N53_2Fin (imp imp_cont)
open IGBlueprint.Lib.N48_4Fin (sig_mem stp stp_sig)
open IGBlueprint.Lib.N29_5Fin (pk continuous_pk)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

variable {c : ThinCut} {G : HGraph} {Ts : Set Lens} {φ ψ : Lens → ℝ → ℝ} {S S' : ℝ → ℂ} {q : Lens → ℝ → ℝ} {L : Lens} {x₀ l₀ h₀ : ℝ} {o : OuterView}
  {γ : ℝ → Sph} {A : ℝ} {τ : ℝ → ℝ}

/-- The path in spherical area is the path `S` after the change of time `τ`. -/
structure Tr (γ : ℝ → Sph) (A : ℝ) (S : ℝ → ℂ) (x₀ : ℝ) (τ : ℝ → ℝ) : Prop where
  pos : 0 < A
  cont : Continuous γ
  zero : γ 0 = pole
  mono : StrictMonoOn τ (Ioc 0 A)
  tcont : ContinuousOn τ (Ioc 0 A)
  last : τ A = x₀
  img : τ '' Ioc 0 A = Iic x₀
  val : ∀ a ∈ Ioc 0 A, γ a = phy S (τ a)

theorem close_iff {X : Type} [PseudoMetricSpace X] {ι : Type} {E : ι → Prop} {F : ι → X} {x : X} :
    x ∈ closure (F '' {i | E i}) ↔ ∀ n : ℕ, ∃ i, E i ∧ dist x (F i) < 1 / ((n : ℝ) + 1) := by
  rw [Metric.mem_closure_iff]
  constructor
  · intro h n
    obtain ⟨_, ⟨i, hi, rfl⟩, h1⟩ := h (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨i, hi, h1⟩
  · intro h ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨i, hi, h1⟩ := h n
    exact ⟨_, ⟨i, hi, rfl⟩, h1.trans hn⟩

/-- Rational times are enough. -/
theorem rat_dense {X : Type} [TopologicalSpace X] {F : ℝ → X} {a : ℝ} (hF : ContinuousOn F (Ioc 0 a)) {t : ℝ} (ht : t ∈ Ioc 0 a) :
    F t ∈ closure ((fun r : ℚ => F r) '' {r : ℚ | 0 < (r : ℝ) ∧ (r : ℝ) < a}) := by
  refine mem_closure_iff.2 fun O hO hx => ?_
  obtain ⟨ρ, ρ0, hρ⟩ := Metric.mem_nhdsWithin_iff.1 ((hF t ht).preimage_mem_nhdsWithin (hO.mem_nhds hx))
  obtain ⟨r, h1, h2⟩ := exists_rat_btwn (show max 0 (t - ρ) < t from max_lt ht.1 (by linarith))
  have h3 : 0 < (r : ℝ) := (le_max_left _ _).trans_lt h1
  exact ⟨_, hρ ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [le_max_right 0 (t - ρ)], h3, h2.le.trans ht.2⟩,
    r, ⟨h3, h2.trans_le ht.2⟩, rfl⟩

/-- The lifted past from its rational times. -/
theorem Pk_closure (H : Sit G c Ts φ ψ S S' q L x₀ l₀ h₀) (hv : valid G o c) (R : Tr γ A S x₀ τ) :
    Pk S x₀ = closure ((fun r : ℚ => pt (pk (S (τ r)))) '' {r : ℚ | 0 < (r : ℝ) ∧ (r : ℝ) < A}) := by
  have hE := H.cfg.era
  have hc : ContinuousOn (fun a : ℝ => pt (pk (S (τ a)))) (Ioc 0 A) :=
    (OnePoint.continuous_coe.comp (continuous_pk.comp hE.one.cS)).comp_continuousOn R.tcont
  refine Subset.antisymm ?_ (closure_minimal ?_ (H.seen hv).2)
  · have h1 : ∀ y ≤ x₀, pt (pk (S y)) ∈ closure ((fun r : ℚ => pt (pk (S (τ r)))) '' {r : ℚ | 0 < (r : ℝ) ∧ (r : ℝ) < A}) := fun y hy => by
      obtain ⟨a, ha, rfl⟩ := (R.img.symm ▸ hy : y ∈ τ '' Ioc 0 A)
      exact rat_dense hc ha
    rw [Pk_eq]
    rintro _ (rfl | ⟨y, hy, rfl⟩)
    · refine isClosed_closure.mem_of_tendsto (b := atBot) (f := fun y => pt (pk (S y))) ?_ ((eventually_le_atBot x₀).mono h1)
      exact (OnePoint.continuous_coe.tendsto _).comp (N29_5Fin.tendsto_pk_right hE.one.top)
    · exact h1 y hy
  · rintro _ ⟨r, hr, rfl⟩
    rw [Pk_eq]
    exact .inr ⟨τ r, by rw [← R.img]; exact ⟨r, ⟨hr.1, hr.2.le⟩, rfl⟩, rfl⟩

/-- **The second mark.** -/
theorem v_iff (H : Sit G c Ts φ ψ S S' q L x₀ l₀ h₀) (hv : valid G o c) (b : ℝ) :
    o.v < b ↔ ∃ p r : ℚ, (p < r ∧ (p : ℝ) < b) ∧ ∀ x : ℚ, p < x ∧ x < r → imp o.f o.time x ∈ Pk S x₀ := by
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := H.seen hv
  have hc : N45_1Fin.Chart (dom G c) o.time o.f := ⟨hv.2.2.1, hv.2.2.2.1⟩
  have h3 : IsClosed {x | imp o.f o.time x ∈ Pk S x₀} := h2.preimage (imp_cont hc)
  constructor
  · intro h
    obtain ⟨p, p1, p2⟩ := exists_rat_btwn (show o.v < min b (o.v + fullTurn) from lt_min h (by rw [ft_eq]; linarith))
    obtain ⟨r, r1, r2⟩ := exists_rat_btwn p2
    refine ⟨p, r, ⟨by exact_mod_cast r1, p2.trans_le (min_le_left _ _)⟩, fun x hx => ?_⟩
    have h4 : (x : ℝ) ∈ interior {x | imp o.f o.time x ∈ Pk S x₀} := by
      rw [h1]
      have x1 : (p : ℝ) < x := by exact_mod_cast hx.1
      have x2 : (x : ℝ) < r := by exact_mod_cast hx.2
      exact ⟨p1.trans x1, x2.trans (r2.trans_le (min_le_right _ _))⟩
    exact (interior_subset h4 : (x : ℝ) ∈ {x | imp o.f o.time x ∈ Pk S x₀})
  · rintro ⟨p, r, ⟨h4, h5⟩, h6⟩
    have h4' : (p : ℝ) < r := by exact_mod_cast h4
    have h7 : Ioo (p : ℝ) r ⊆ {x | imp o.f o.time x ∈ Pk S x₀} := fun x hx => by
      refine h3.closure_subset (mem_closure_iff.2 fun O hO hxO => ?_)
      obtain ⟨u, w, huw, hs⟩ := mem_nhds_iff_exists_Ioo_subset.1 ((hO.inter isOpen_Ioo).mem_nhds ⟨hxO, hx⟩)
      obtain ⟨t, t1, t2⟩ := exists_rat_btwn (huw.1.trans huw.2)
      obtain ⟨t3, t4⟩ := hs ⟨t1, t2⟩
      exact ⟨t, t3, h6 t ⟨by exact_mod_cast t4.1, by exact_mod_cast t4.2⟩⟩
    have h8 := interior_maximal h7 isOpen_Ioo
    rw [h1] at h8
    refine lt_of_le_of_lt (not_lt.1 fun hlt => ?_) h5
    have h9 : (p + min o.v (r : ℝ)) / 2 ∈ Ioo (p : ℝ) r := by
      have := lt_min hlt h4'
      exact ⟨by linarith, by linarith [min_le_right o.v (r : ℝ)]⟩
    have := (h8 h9).1
    linarith [min_le_left o.v (r : ℝ)]

/-- The past in the plane is the path in area up to a time. -/
theorem phy_area (R : Tr γ A S x₀ τ) {a : ℝ} (ha : a ∈ Ioc 0 A) : Phy S (τ a) = γ '' Icc 0 a := by
  have h0 : ∀ t ∈ Ioc 0 a, t ∈ Ioc 0 A := fun t ht => ⟨ht.1, ht.2.trans ha.2⟩
  ext w
  constructor
  · rintro (rfl | ⟨y, hy, rfl⟩)
    · exact ⟨0, ⟨le_rfl, ha.1.le⟩, R.zero⟩
    · have h1 : y ∈ τ '' Ioc 0 A := by
        rw [R.img, ← R.last]; exact le_trans hy (R.mono.monotoneOn ha ⟨R.pos, le_rfl⟩ ha.2)
      obtain ⟨t, ht, rfl⟩ := h1
      exact ⟨t, ⟨ht.1.le, (R.mono.le_iff_le ht ha).1 hy⟩, R.val t ht⟩
  · rintro ⟨t, ht, rfl⟩
    rcases ht.1.eq_or_lt with rfl | h1
    · rw [R.zero]; exact .inl rfl
    · have h2 := h0 t ⟨h1, ht.2⟩
      rw [R.val t h2]; exact .inr ⟨_, R.mono.monotoneOn h2 ha ht.2, rfl⟩

theorem phy_closure (R : Tr γ A S x₀ τ) {a : ℝ} (ha : a ∈ Ioc 0 A) :
    Phy S (τ a) = closure ((fun r : ℚ => γ r) '' {r : ℚ | 0 < (r : ℝ) ∧ (r : ℝ) < a}) := by
  rw [phy_area R ha]
  refine Subset.antisymm ?_ (closure_minimal ?_ (isCompact_Icc.image R.cont).isClosed)
  · rintro _ ⟨t, ht, rfl⟩
    have h1 : ∀ t ∈ Ioc 0 a, γ t ∈ closure ((fun r : ℚ => γ r) '' {r : ℚ | 0 < (r : ℝ) ∧ (r : ℝ) < a}) := fun t ht => rat_dense R.cont.continuousOn ht
    have h2 : IsClosed (γ ⁻¹' closure ((fun r : ℚ => γ r) '' {r : ℚ | 0 < (r : ℝ) ∧ (r : ℝ) < a})) := isClosed_closure.preimage R.cont
    have h3 := h2.closure_subset_iff.2 h1
    rw [closure_Ioc ha.1.ne] at h3
    exact h3 ht
  · rintro _ ⟨r, hr, rfl⟩; exact ⟨r, ⟨hr.1.le, hr.2.le⟩, rfl⟩

/-- Some rational boundary point is not visited. -/
theorem free_rat (H : Sit G c Ts φ ψ S S' q L x₀ l₀ h₀) (hv : valid G o c) {y : ℝ} (hy : ck Ts φ ψ q y < ck Ts φ ψ q x₀) :
    ∃ x : ℚ, (o.v < x ∧ (x : ℝ) < o.v + fullTurn) ∧ o.f (cpt x) ∉ Phy S y := by
  obtain ⟨x, hx, h⟩ := H.free hv hy
  have hO : IsOpen (Ioo o.v (o.v + fullTurn) ∩ {x : ℝ | o.f (cpt x) ∈ (Phy S y)ᶜ}) :=
    isOpen_Ioo.inter ((phy_closed H.cfg.era.one y).isOpen_compl.preimage (N53_2Fin.f_cont ⟨hv.2.2.1, hv.2.2.2.1⟩))
  obtain ⟨u, w, huw, hs⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hO.mem_nhds ⟨hx, h⟩)
  obtain ⟨t, t1, t2⟩ := exists_rat_btwn (huw.1.trans huw.2)
  exact ⟨t, (hs ⟨t1, t2⟩).1, (hs ⟨t1, t2⟩).2⟩

/-- **The first mark.** -/
theorem w_iff (H : Sit G c Ts φ ψ S S' q L x₀ l₀ h₀) (hv : valid G o c) (R : Tr γ A S x₀ τ) (b : ℝ) :
    o.w < b ↔ ∃ a : ℚ, (0 < (a : ℝ) ∧ (a : ℝ) < A) ∧ (∃ x : ℚ, (o.v < x ∧ (x : ℝ) < o.v + fullTurn) ∧ o.f (cpt x) ∉ Phy S (τ a)) ∧
      ∃ b' : ℚ, (b' : ℝ) < b ∧ ∀ x : ℚ, (o.v < x ∧ (x : ℝ) < o.v + fullTurn) → o.f (cpt x) ∉ Phy S (τ a) → x < b' := by
  have hE := H.cfg.era
  have hm := hE.toTwo.ck_mono
  have pm : ∀ {y y' : ℝ}, y ≤ y' → Phy S y ⊆ Phy S y' := fun h => insert_subset_insert (image_mono (Iic_subset_Iic.2 h))
  constructor
  · intro h
    obtain ⟨b', b1, b2⟩ := exists_rat_btwn h
    obtain ⟨y, hy, hf⟩ := H.far hv (sub_pos.2 b1)
    -- a little later
    obtain ⟨u, y₁, hu, hs⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hE.toTwo.ck_cont.continuousAt.preimage_mem_nhds (Iio_mem_nhds hy))
    have hyx : y < x₀ := hm.reflect_lt hy
    set y₂ := min ((y + y₁) / 2) x₀ with hy₂
    have h1 : y < y₂ := lt_min (by linarith [hu.2]) hyx
    have h2 : ck Ts φ ψ q y₂ < ck Ts φ ψ q x₀ := hs ⟨hu.1.trans h1, (min_le_left _ _).trans_lt (by linarith [hu.2])⟩
    obtain ⟨a₀, ha₀, e0⟩ := (R.img.symm ▸ hyx.le : y ∈ τ '' Ioc 0 A)
    obtain ⟨a₂, ha₂, e2⟩ := (R.img.symm ▸ (min_le_right _ _ : y₂ ≤ x₀) : y₂ ∈ τ '' Ioc 0 A)
    have h3 : a₀ < a₂ := (R.mono.lt_iff_lt ha₀ ha₂).1 (by rw [e0, e2]; exact h1)
    obtain ⟨a, a1, a2⟩ := exists_rat_btwn h3
    have haI : (a : ℝ) ∈ Ioc 0 A := ⟨ha₀.1.trans a1, a2.le.trans ha₂.2⟩
    have h4 : ck Ts φ ψ q (τ a) < ck Ts φ ψ q x₀ := (hm (by rw [← e2]; exact R.mono.monotoneOn haI ha₂ a2.le)).trans_lt h2
    refine ⟨a, ⟨haI.1, a2.trans_le ha₂.2⟩, free_rat H hv h4, b', b2, fun x hx hn => ?_⟩
    have h5 : y ≤ τ a := by rw [← e0]; exact R.mono.monotoneOn ha₀ haI a1.le
    have h6 : |(x : ℝ) - o.w| < b' - o.w := not_le.1 fun h => hn (pm h5 (hf x ⟨hx.1.le, hx.2.le⟩ h))
    have := (abs_lt.1 h6).2
    exact_mod_cast (by linarith : (x : ℝ) < b')
  · rintro ⟨a, ha, ⟨x, hx, hn⟩, b', hb', h⟩
    by_contra hc
    have h1 : 0 < o.w - b' := by linarith [not_lt.1 hc]
    have h2 : ck Ts φ ψ q (τ a) < ck Ts φ ψ q x₀ := not_le.1 fun h => hn (H.full hv h x)
    obtain ⟨y, hy, hf⟩ := H.far hv h1
    have h3 : ck Ts φ ψ q (max (τ a) y) < ck Ts φ ψ q x₀ := by rw [hm.map_max]; exact max_lt h2 hy
    obtain ⟨x', hx', hn'⟩ := free_rat H hv h3
    have h4 := h x' hx' fun h => hn' (pm (le_max_left _ _) h)
    have h5 : |(x' : ℝ) - o.w| < o.w - b' := not_le.1 fun h => hn' (pm (le_max_right _ _) (hf x' ⟨hx'.1.le, hx'.2.le⟩ h))
    have h6 := (abs_lt.1 h5).1
    have h7 : (x' : ℝ) < b' := by exact_mod_cast h4
    linarith

end IGBlueprint.Lib.N53_3Fin.Me
