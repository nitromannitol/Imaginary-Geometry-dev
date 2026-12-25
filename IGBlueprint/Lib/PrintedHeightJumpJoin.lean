import IGBlueprint.Lib.PrintedHeightJumpApart
import IGBlueprint.Lib.PrintedHeightJumpSides
import IGBlueprint.Lib.PrintedHeightJumpMeet
import IGBlueprint.Lib.N27_2Chart
import IGBlueprint.Lib.PrintedHeightJump

/-! A chart of the two arms at the common point, one along a straight line and one along the line along
which the chart of a component is run, and its overlap with that chart. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex

namespace IGBlueprint.PrintedHeightJump.Wind
open IGBlueprint IGBlueprint.Lib.N27_2

lemma kd_sub_closure {r ρ : ℝ} (h : ρ < r) : kd 0 ρ ⊆ closure (halfDisk r) := by
  intro z hz
  have h1 : z ∈ closure {w : ℂ | 0 < w.im} := by
    rw [Complex.closure_setOf_lt_im]; exact hz.1
  have h2 : z ∈ ball (0:ℂ) r := by
    have := hz.2
    rw [ofReal_zero, sub_zero] at this
    exact mem_ball_zero_iff.2 (this.trans_lt h)
  have := isOpen_ball.inter_closure ⟨h2, h1⟩
  refine closure_mono ?_ this
  exact fun w hw => ⟨hw.2, hw.1⟩

/-- When the line `A` is straight and the component lies on its right, the two arms from the common point
have a chart of their own, which overlaps the given chart of the component. -/
theorem arms {O : Set ℂ} (hO : IsOpen O) (F : Flattening) (hF : PairLift univ F.F F.L)
    {A B : ℝ → ℂ} {Ia Ib : Set ℝ} {s t : ℝ} (sO : A s ∈ O) (common : A s = B t)
    (Aarc : ∃ d > 0, Icc (s-d) (s+d) ⊆ Ia ∧ ContinuousOn A (Icc (s-d) (s+d)) ∧
      InjOn A (Icc (s-d) (s+d)))
    (Aiso : ∀ N ∈ 𝓝 s, A s ∉ closure (A '' (Ia \ N)))
    (Barc : ∃ d > 0, Icc (t-d) (t+d) ⊆ Ib ∧ ContinuousOn B (Icc (t-d) (t+d)) ∧ InjOn B (Icc (t-d) (t+d)))
    (Biso : ∀ N ∈ 𝓝 t, B t ∉ closure (B '' ((Ib ∩ Iic t) \ N)))
    (A0 : F.F (A s) = 0)
    (Aflat : ∃ N ∈ 𝓝 s, StrictMonoOn (fun u => (F.F (A u)).re) N ∧ ∀ u ∈ N, (F.F (A u)).im = 0)
    (Ble : ∀ᶠ v in 𝓝[<] t, (F.F (B v)).im ≤ 0)
    (Blt : ∃ᶠ v in 𝓝[<] t, (F.F (B v)).im < 0)
    {C : Set ℂ} {ψ : ℂ → ℂ} {τ : ℝ → ℝ}
    (hC : IsComp (O \ (A '' Ia ∪ B '' (Ib ∩ Iic t))) C)
    (ψd : DifferentiableOn ℂ ψ {z : ℂ | 0 < z.im}) (ψC : ψ '' {z : ℂ | 0 < z.im} = C)
    (ψc : ContinuousOn ψ (dom 0 1)) (ψi : InjOn ψ (dom 0 1))
    (τc : ContinuousOn τ (Icc 0 1)) (τm : StrictAntiOn τ (Icc 0 1)) (τ0 : τ 0 = t)
    (ψτ : ∀ x ∈ Icc (0:ℝ) 1, ψ (x:ℂ) = B (τ x)) :
    ψ 0 = A s ∧ (∀ z : ℂ, 0 < z.im → ψ z ∉ A '' Ia) ∧
    ∃ r > 0, ∃ φ : ℂ → ℂ, ∃ g h : ℝ → ℝ,
      (ContinuousOn φ (kd 0 r) ∧ InjOn φ (kd 0 r) ∧ DifferentiableOn ℂ φ (hd 0 r)) ∧
      (ContinuousOn g (Icc (-r) r) ∧ StrictMonoOn g (Icc (-r) r) ∧ g 0 = 0) ∧
      (ContinuousOn h (Icc 0 r) ∧ StrictMonoOn h (Icc 0 r) ∧ h 0 = 0 ∧ MapsTo h (Icc 0 r) (Icc 0 1) ∧
        ∀ x ∈ Icc 0 r, φ x = ψ (h x)) ∧
      (∀ x ∈ Icc (-r) 0, s - g x ∈ Ia ∧ φ x = A (s - g x)) ∧
      (φ '' hd 0 r ⊆ ψ '' {z : ℂ | 0 < z.im}) ∧
      ∀ x ∈ Ioo (-r) r, φ x ∉ ψ '' {z : ℂ | 0 < z.im} := by
  obtain ⟨d, d0, sub1, Ac, Ai1, Aim, Are, sub2, Bc2, Bi2, Ble'⟩ :=
    radius F Aarc Barc Aflat Ble
  -- the chart of the component lies below the line
  obtain ⟨τ1t, θ, val, θc, θ0, θanti, small⟩ := back τc τm τ0
  have CK : C ⊆ O \ (A '' Ia ∪ B '' (Ib ∩ Iic t)) := by
    obtain ⟨z0, -, e⟩ := hC
    rw [e]; exact connectedComponentIn_subset _ _
  have ψmem : ∀ z : ℂ, 0 < z.im → ψ z ∈ C := fun z hz => ψC ▸ mem_image_of_mem ψ hz
  have z01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have ψ0 : ψ 0 = A s := by
    have := ψτ 0 z01
    rw [ofReal_zero, τ0] at this
    rw [this, common]
  have neg : ∀ η : ℝ, 0 < η → ∃ x : ℝ, x ∈ Ioo 0 η ∧ x ≤ 1 ∧ (F.F (ψ (x:ℂ))).im < 0 := by
    intro η η0
    obtain ⟨δ, δ0, hs⟩ := small η η0
    have ev : ∀ᶠ v in 𝓝[<] t, v ∈ Ioo (t-δ) t :=
      Ioo_mem_nhdsLT (by linarith)
    obtain ⟨v, vn, vI⟩ := (Blt.and_eventually ev).exists
    obtain ⟨vm, θv⟩ := hs v ⟨vI.1.le, vI.2.le⟩
    have tt : t ∈ Icc (τ 1) t := ⟨τ1t.le, le_rfl⟩
    have θ0' : 0 < θ v := θ0 ▸ θanti vm tt vI.2
    refine ⟨θ v, ⟨θ0', θv⟩, (val v vm).1.2, ?_⟩
    rw [ψτ _ (val v vm).1, (val v vm).2]; exact vn
  have low := below F (Ia := Ia) d0 sub1 Ac Aim Are A0 ψc ψ0
    (fun z hz h => (CK (ψmem z hz)).2 (Or.inl h)) neg
  obtain ⟨δ, δ0, apart'⟩ := apart F hF d0 Aim Are A0 ψd ψc ψi τc τm τ0 ψτ common low
  -- the chart along both arms
  set D := min (min δ d) (t - τ 1) / 2 with hD
  have D0 : 0 < D := half_pos (lt_min (lt_min δ0 d0) (by linarith))
  have Dδ : D ≤ δ := by
    have h1 : min (min δ d) (t - τ 1) ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have Dd : D ≤ d := by
    have h1 : min (min δ d) (t - τ 1) ≤ d := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have Dτ : D ≤ t - τ 1 := by
    have h1 : min (min δ d) (t - τ 1) ≤ t - τ 1 := min_le_right _ _
    linarith
  set p : ℝ → ℂ := fun x => A (s - min x 0) + B (t - max x 0) - A s with hp
  have pneg : ∀ x : ℝ, x ≤ 0 → p x = A (s - x) := by
    intro x hx
    simp only [hp, min_eq_left hx, max_eq_right hx, sub_zero]
    rw [common]; ring
  have ppos : ∀ x : ℝ, 0 ≤ x → p x = B (t - x) := by
    intro x hx
    simp only [hp, min_eq_right hx, max_eq_left hx, sub_zero]
    ring
  have mA : ∀ x ∈ Icc (-D) D, s - min x 0 ∈ Icc (s-d) (s+d) := by
    intro x hx
    have h1 : min x 0 ≤ 0 := min_le_right _ _
    have h2 : -D ≤ min x 0 := le_min hx.1 (by linarith)
    constructor <;> linarith
  have mB : ∀ x ∈ Icc (-D) D, t - max x 0 ∈ Icc (t-d) (t+d) := by
    intro x hx
    have h1 : 0 ≤ max x 0 := le_max_right _ _
    have h2 : max x 0 ≤ D := max_le hx.2 D0.le
    constructor <;> linarith
  have pc : ContinuousOn p (Icc (-D) D) :=
    ((Ac.comp (by fun_prop) mA).add (Bc2.comp (by fun_prop) mB)).sub continuousOn_const
  have cross : ∀ x y : ℝ, x ∈ Icc (-D) D → y ∈ Icc (-D) D → x ≤ 0 → 0 < y → p x ≠ p y := by
    intro x y hx hy x0 y0 e
    rw [pneg x x0, ppos y y0.le] at e
    rcases x0.lt_or_eq with x0 | x0
    · exact apart' (t - y) ⟨by linarith [hy.2], by linarith⟩ (s - x)
        ⟨by linarith, by linarith [hx.1]⟩ e
    · rw [x0, sub_zero, common] at e
      have := Bi2 (x₁ := t) ⟨by linarith, by linarith⟩ (x₂ := t - y)
        ⟨by linarith [hy.2], by linarith⟩ e
      linarith
  have pi : InjOn p (Icc (-D) D) := by
    intro x hx y hy e
    rcases le_or_gt x 0 with x0 | x0 <;> rcases le_or_gt y 0 with y0 | y0
    · rw [pneg x x0, pneg y y0] at e
      have := Ai1 ⟨by linarith, by linarith [hx.1]⟩ ⟨by linarith, by linarith [hy.1]⟩ e
      linarith
    · exact absurd e (cross x y hx hy x0 y0)
    · exact absurd e.symm (cross y x hy hx y0 x0)
    · rw [ppos x x0.le, ppos y y0.le] at e
      have := Bi2 (x₁ := t - x) ⟨by linarith [hx.2], by linarith⟩ (x₂ := t - y)
        ⟨by linarith [hy.2], by linarith⟩ e
      linarith
  obtain ⟨r, φ, g, r0, φc0, φi0, φd0, gc, g0, gm, φg⟩ := chart D0 pc pi
  obtain ⟨c, c0, hc⟩ := Metric.continuousAt_iff.1 (gc.continuousAt (x := 0)) D D0
  set r1 := min (c/2) (r/2) with hr1
  have r10 : 0 < r1 := lt_min (half_pos c0) (half_pos r0)
  have r1r : r1 < r := (min_le_right _ _).trans_lt (half_lt_self r0)
  have gD : ∀ x ∈ Icc (-r1) r1, |g x| < D := by
    intro x hx
    have h1 : |x| ≤ r1 := abs_le.2 hx
    have := hc (x := x) (by
      rw [Real.dist_eq, sub_zero]
      exact h1.trans_lt ((min_le_left _ _).trans_lt (half_lt_self c0)))
    rwa [g0, Real.dist_eq, sub_zero] at this
  have gm1 : StrictMonoOn g (Icc (-r1) r1) := gm.mono (Icc_subset_Icc (by linarith) r1r.le)
  have zr : (0:ℝ) ∈ Icc (-r1) r1 := ⟨by linarith, r10.le⟩
  have φA : ∀ x ∈ Icc (-r1) 0, g x ≤ 0 ∧ φ x = A (s - g x) := by
    intro x hx
    have h1 : g x ≤ 0 := g0 ▸ gm1.monotoneOn ⟨hx.1, by linarith [hx.2]⟩ zr hx.2
    exact ⟨h1, by rw [φg, pneg _ h1]⟩
  have φB : ∀ x ∈ Icc 0 r1, 0 ≤ g x ∧ φ x = B (t - g x) := by
    intro x hx
    have h1 : 0 ≤ g x := g0 ▸ gm1.monotoneOn zr ⟨by linarith [hx.1], hx.2⟩ hx.1
    exact ⟨h1, by rw [φg, ppos _ h1]⟩
  have φ0 : φ 0 = A s := by
    have := (φA 0 ⟨by linarith, le_rfl⟩).2
    rwa [ofReal_zero, g0, sub_zero] at this
  have φc : ContinuousOn φ (kd 0 r1) := φc0.mono (kd_sub_closure r1r)
  have φi : InjOn φ (kd 0 r1) := φi0.mono (kd_sub_closure r1r)
  have φd : DifferentiableOn ℂ φ (hd 0 r1) := by
    refine φd0.mono fun w hw => ⟨hw.1, ?_⟩
    have := hw.2
    rw [ofReal_zero, sub_zero] at this
    exact mem_ball_zero_iff.2 (this.trans r1r)
  have Bim : ∀ x ∈ Icc 0 r1, (F.F (φ x)).im ≤ 0 := by
    intro x hx
    obtain ⟨h1, e⟩ := φB x hx
    rcases h1.lt_or_eq with h1 | h1
    · rw [e]
      have h2 := (abs_lt.1 (gD x ⟨by linarith [hx.1], hx.2⟩)).2
      exact Ble' _ ⟨by linarith, by linarith⟩
    · rw [e, ← h1, sub_zero, ← common, A0, zero_im]
  have mAu : ∀ x ∈ Icc (-r1) 0, s - g x ∈ Icc (s-d) (s+d) := by
    intro x hx
    have h1 := (φA x hx).1
    have h2 := (abs_lt.1 (gD x ⟨hx.1, by linarith [hx.2]⟩)).1
    constructor <;> linarith
  obtain ⟨r2, r20, neg2⟩ := lower_side r10 F hF φc φi φd (by rw [φ0, A0])
    (fun x hx => by rw [(φA x hx).2]; exact Aim _ (mAu x hx))
    (fun x hx => by
      have hx' : x ∈ Icc (-r1) 0 := ⟨hx.1, hx.2.le⟩
      have h1 : g x < 0 := g0 ▸ gm1 ⟨hx.1, by linarith [hx.2]⟩ zr hx.2
      have := Are (show s ∈ Icc (s-d) (s+d) from ⟨by linarith, by linarith⟩) (mAu x hx')
        (by linarith)
      rw [(φA x hx').2]
      simpa [A0] using this) Bim
  -- a half disk which `φ` maps into the component
  have gr1 : 0 < g r1 := g0 ▸ gm1 zr ⟨by linarith, le_rfl⟩ r10
  set V : Set ℂ := O ∩ (closure (A '' (Ia \ Ioo (s-d) (s+d))))ᶜ ∩
    (closure (B '' ((Ib ∩ Iic t) \ Ioo (t - g r1) (t + g r1))))ᶜ with hV
  have Vo : IsOpen V :=
    (hO.inter isClosed_closure.isOpen_compl).inter isClosed_closure.isOpen_compl
  have AsV : A s ∈ V := by
    refine ⟨⟨sO, Aiso _ (Ioo_mem_nhds (by linarith) (by linarith))⟩, ?_⟩
    rw [common]
    exact Biso _ (Ioo_mem_nhds (by linarith) (by linarith))
  have zk : (0:ℂ) ∈ kd 0 r1 := ⟨by simp, by simpa using r10.le⟩
  have pre : φ ⁻¹' V ∈ 𝓝[kd 0 r1] (0:ℂ) :=
    (φc 0 zk).preimage_mem_nhdsWithin (Vo.mem_nhds (by rw [φ0]; exact AsV))
  obtain ⟨c5, c50, h5⟩ := Metric.mem_nhdsWithin_iff.1 pre
  set r3 := min (min (c5/2) r2) r1 with hr3
  have r30 : 0 < r3 := lt_min (lt_min (half_pos c50) r20) r10
  have r31 : r3 ≤ r1 := min_le_right _ _
  have r32 : r3 ≤ r2 := (min_le_left _ _).trans (min_le_right _ _)
  have r35 : r3 < c5 :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self c50)
  have kd31 : kd 0 r3 ⊆ kd 0 r1 := fun w hw => ⟨hw.1, hw.2.trans r31⟩
  have hd31 : hd 0 r3 ⊆ hd 0 r1 := fun w hw => ⟨hw.1, hw.2.trans_le r31⟩
  have into : φ '' hd 0 r3 ⊆ O \ (A '' Ia ∪ B '' (Ib ∩ Iic t)) := by
    rintro y ⟨w, hw, rfl⟩
    have wn : ‖w‖ < r3 := by simpa using hw.2
    have wV : φ w ∈ V :=
      h5 ⟨mem_ball_zero_iff.2 (wn.trans r35), kd31 (hd_sub 0 r3 hw)⟩
    have im2 : (F.F (φ w)).im < 0 := neg2 w ⟨hw.1, hw.2.trans_le r32⟩
    refine ⟨wV.1.1, ?_⟩
    rintro (⟨u, hu, e⟩ | ⟨v, hv, e⟩)
    · by_cases h : u ∈ Ioo (s-d) (s+d)
      · rw [← e, Aim u (Ioo_subset_Icc_self h)] at im2
        exact lt_irrefl _ im2
      · exact wV.1.2 (subset_closure ⟨u, ⟨hu, h⟩, e⟩)
    · by_cases h : v ∈ Ioo (t - g r1) (t + g r1)
      · have vt : v ≤ t := hv.2
        obtain ⟨x, hx, ex⟩ := intermediate_value_Icc r10.le gc.continuousOn
          (show t - v ∈ Icc (g 0) (g r1) from ⟨by rw [g0]; linarith, by linarith [h.1]⟩)
        have e1 : φ x = φ w := by
          rw [(φB x hx).2, ex, ← e]; congr 1; ring
        have xk : (x:ℂ) ∈ kd 0 r1 := by
          refine ⟨by simp, ?_⟩
          rw [ofReal_zero, sub_zero, norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]
          exact hx.2
        have := φi xk (hd_sub 0 r1 (hd31 hw)) e1
        have h1 := hw.1
        rw [← this, ofReal_im] at h1
        exact lt_irrefl _ h1
      · exact wV.2 (subset_closure ⟨v, ⟨hv, h⟩, e⟩)
  -- the two charts overlap
  set h : ℝ → ℝ := fun x => θ (t - g x) with hh
  have mg : ∀ x ∈ Icc 0 r3, t - g x ∈ Icc (τ 1) t := by
    intro x hx
    have x1 : x ∈ Icc (-r1) r1 := ⟨by linarith [hx.1], hx.2.trans r31⟩
    have h1 := (φB x ⟨hx.1, hx.2.trans r31⟩).1
    have h2 := (abs_lt.1 (gD x x1)).2
    constructor <;> linarith
  have hcont : ContinuousOn h (Icc 0 r3) :=
    θc.comp (continuousOn_const.sub gc.continuousOn) mg
  have hmono : StrictMonoOn h (Icc 0 r3) := by
    intro x hx y hy xy
    have x1 : x ∈ Icc (-r1) r1 := ⟨by linarith [hx.1], hx.2.trans r31⟩
    have y1 : y ∈ Icc (-r1) r1 := ⟨by linarith [hy.1], hy.2.trans r31⟩
    have := gm1 x1 y1 xy
    exact θanti (mg y hy) (mg x hx) (by linarith)
  have h00 : h 0 = 0 := by simp only [hh, g0, sub_zero, θ0]
  have h01 : MapsTo h (Icc 0 r3) (Icc 0 1) := fun x hx => (val _ (mg x hx)).1
  have he : ∀ x ∈ Icc 0 r3, φ x = ψ (h x) := by
    intro x hx
    rw [(φB x ⟨hx.1, hx.2.trans r31⟩).2, ψτ _ (h01 hx), (val _ (mg x hx)).2]
  have φc3 := φc.mono kd31
  have φi3 := φi.mono kd31
  have φd3 := φd.mono hd31
  have sub : φ '' hd 0 r3 ⊆ ψ '' {z : ℂ | 0 < z.im} := by
    obtain ⟨w, hw, z, z0, e, -⟩ := meet φc3 φi3 φd3 ψd ψc ψi hcont hmono h01 he
      (x0 := r3/2) (e := r3/4) (by linarith) (by linarith) (by linarith)
    have w3 : w ∈ hd 0 r3 := by
      refine ⟨hw.1, ?_⟩
      have h1 := hw.2
      have h2 := norm_le_norm_sub_add w ((r3/2 : ℝ) : ℂ)
      have h3 : ‖((r3/2 : ℝ) : ℂ)‖ = r3/2 := by
        rw [norm_real, Real.norm_eq_abs, abs_of_pos (half_pos r30)]
      rw [ofReal_zero, sub_zero]; linarith
    have wC : φ w ∈ C := e ▸ ψmem z z0
    have pc3 : IsPreconnected (φ '' hd 0 r3) :=
      (convex_hd 0 r3).isPreconnected.image φ φd3.continuousOn
    have := pc3.subset_connectedComponentIn (mem_image_of_mem φ w3) into
    obtain ⟨z0', -, eC⟩ := hC
    rw [ψC, eC, connectedComponentIn_eq (eC ▸ wC)]
    exact this
  have edge : ∀ x ∈ Ioo (-r3) r3, φ x ∉ ψ '' {z : ℂ | 0 < z.im} := by
    intro x hx hmem
    rw [ψC] at hmem
    refine (CK hmem).2 ?_
    rcases le_total x 0 with x0 | x0
    · have x1 : x ∈ Icc (-r1) 0 := ⟨by linarith [hx.1], x0⟩
      exact Or.inl ⟨_, sub1 (mAu x x1), (φA x x1).2.symm⟩
    · have x1 : x ∈ Icc 0 r1 := ⟨x0, by linarith [hx.2]⟩
      have h1 := (φB x x1).1
      have h2 := (abs_lt.1 (gD x ⟨by linarith, x1.2⟩)).2
      exact Or.inr ⟨t - g x, ⟨sub2 ⟨by linarith, by linarith⟩, by show t - g x ≤ t; linarith⟩,
        (φB x x1).2.symm⟩
  have sub3 : Icc (-r3) r3 ⊆ Icc (-r1) r1 := Icc_subset_Icc (by linarith) r31
  refine ⟨ψ0, fun z hz h => (CK (ψmem z hz)).2 (Or.inl h), r3, r30, φ, g, h, ⟨φc3, φi3, φd3⟩,
    ⟨gc.continuousOn, gm1.mono sub3, g0⟩, ⟨hcont, hmono, h00, h01, he⟩, fun x hx => ?_, sub, edge⟩
  have x1 : x ∈ Icc (-r1) 0 := ⟨by linarith [hx.1], hx.2⟩
  exact ⟨sub1 (mAu x x1), (φA x x1).2⟩

end IGBlueprint.PrintedHeightJump.Wind
