import IGBlueprint.Lib.N79_1RulLauVal
import IGBlueprint.Lib.N79_1RulLauEdg
import IGBlueprint.Lib.N59_2BoundaryActual

/-!
# `EdgeFieldStep`: the heights in the half-plane, also at contacts

`wall_half`: a half disc with its wall on the path of a stage and its inside off the path. The field has the flow line height at the centre, also when the path
touches the real line there. One constant is read at all wall points near the centre (`some_value`), and at a point in the open half-plane the height
is known (`Held.banked`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Rul.Lau

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N62_8Fin

variable {k x₀ θ : ℝ} {w : Word} {g : HField} {Y : Stage} {σ : Side} {r ℓ : ℝ} {Φ : ℂ → ℂ} {L : ℂ → ℂ → ℝ} {α : ℂ → ℝ} {ν : ℝ → ℝ}

/-- A half disc with its wall on the path of the stage. -/
structure Wally (Y : Stage) (σ : Side) (r : ℝ) (Φ : ℂ → ℂ) (L : ℂ → ℂ → ℝ) (α : ℂ → ℝ) (ν : ℝ → ℝ) : Prop where
  pos : 0 < r
  cont : ContinuousOn Φ (closure (halfDisk r))
  inj : InjOn Φ (closure (halfDisk r))
  diff : DifferentiableOn ℂ Φ (halfDisk r)
  lift : Lift (halfDisk r) Φ α
  pair : PairLift (closure (halfDisk r)) Φ L
  diag : ∀ z ∈ halfDisk r, Tendsto (L z) (𝓝[≠] z) (𝓝 (α z))
  up : MapsTo Φ (halfDisk r) H
  time : ContinuousOn ν (Ioo (-r) r)
  mono : StrictMonoOn (fun x => σ.opp.sign * ν x) (Ioo (-r) r)
  mem : ∀ x ∈ Ioo (-r) r, ν x ∈ Ioo (0 : ℝ) 1 ∧ Φ (x : ℝ) = value (Y.path.run (ν x))
  off : ∀ z ∈ halfDisk r, ∀ x ∈ Ioo (-r) r, ∀ t ∈ Icc 0 (ν x), Φ z ≠ value (Y.path.run t)

theorem base_cl {r' : ℝ} (h : r' ≤ r) : base r' ⊆ closure (halfDisk r) := fun _ hz => N27_6Fin.mem_clHalf hz.1 (hz.2.trans_le h)

theorem half_up {t : ℝ} (h : Y.path.run t ∈ half) : 0 < (value (Y.path.run t)).im := by
  obtain ⟨z, hz, e⟩ := h
  rw [← e]; exact hz

theorem up_half {t : ℝ} (h1 : Y.path.run t ≠ pole) (h : 0 < (value (Y.path.run t)).im) : Y.path.run t ∈ half :=
  ⟨value (Y.path.run t), h, N79_1Cross.pt_value h1⟩

/-- The wall enters the open half-plane in each interval. -/
theorem Wally.hit (W : Wally Y σ r Φ L α ν) (hY : N79_1RulCal.Held k x₀ θ g Y) {x y : ℝ} (hx : x ∈ Ioo (-r) r) (hy : y ∈ Ioo (-r) r) (hxy : x < y) :
    ∃ z ∈ Ioo x y, 0 < (Φ (z : ℝ)).im := by
  have hsub : Icc x y ⊆ Ioo (-r) r := fun z hz => ⟨hx.1.trans_le hz.1, hz.2.trans_lt hy.2⟩
  have hc := W.time.mono hsub
  have hne : ν x ≠ ν y := fun e => (W.mono hx hy hxy).ne (by simp only [e])
  have key : ∃ z ∈ Ioo x y, Y.path.run (ν z) ∈ half := by
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨t, ht, h1⟩ := hY.leaves _ _ (W.mem x hx).1.1.le h (W.mem y hy).1.2
      obtain ⟨z, hz, rfl⟩ := intermediate_value_Ioo hxy.le hc ht
      exact ⟨z, hz, h1⟩
    · obtain ⟨t, ht, h1⟩ := hY.leaves _ _ (W.mem y hy).1.1.le h (W.mem x hx).1.2
      obtain ⟨z, hz, rfl⟩ := intermediate_value_Ioo' hxy.le hc ht
      exact ⟨z, hz, h1⟩
  obtain ⟨z, hz, h1⟩ := key
  exact ⟨z, hz, by rw [(W.mem z (hsub (Ioo_subset_Icc_self hz))).2]; exact half_up h1⟩

/-- A wall point with a later time in the open half-plane. -/
theorem Wally.later (W : Wally Y σ r Φ L α ν) (hY : N79_1RulCal.Held k x₀ θ g Y) :
    ∃ x ∈ Ioo (-r) r, ν 0 < ν x ∧ 0 < (Φ (x : ℝ)).im := by
  have hr := W.pos
  have h0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
  cases σ
  · have h1 : r / 2 ∈ Ioo (-r) r := ⟨by linarith, by linarith⟩
    obtain ⟨x, hx, h2⟩ := W.hit hY h0 h1 (by linarith)
    have hxr : x ∈ Ioo (-r) r := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h3 : (1 : ℝ) * ν 0 < 1 * ν x := W.mono h0 hxr hx.1
    exact ⟨x, hxr, by linarith, h2⟩
  · have h1 : -(r / 2) ∈ Ioo (-r) r := ⟨by linarith, by linarith⟩
    obtain ⟨x, hx, h2⟩ := W.hit hY h1 h0 (by linarith)
    have hxr : x ∈ Ioo (-r) r := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h3 : (-1 : ℝ) * ν x < -1 * ν 0 := W.mono hxr h0 hx.2
    exact ⟨x, hxr, by linarith, h2⟩

/-- The known height at a wall point in the open half-plane. -/
theorem Wally.known (W : Wally Y σ r Φ L α ν) (hY : N79_1RulCal.Held k x₀ θ g Y)
    (hℓ : ∀ x ∈ Ioo (-r) r, ∀ y ∈ Ioo (-r) r, x < y → bankHeight k (boundaryPassage k 0 Y.path) σ L ν x y = ℓ)
    {x : ℝ} (hx : x ∈ Ioo (-r) r) (hu : 0 < (Φ (x : ℝ)).im) : ∃ r' > 0, |x| + r' ≤ r ∧
      boundaryValue (coordField (hCap r') (fun z => Φ (z + (x : ℂ))) (fun z => α (z + (x : ℂ))) (chi k) (fromRoot k x₀ θ g)) (Ioo (-r') r') ℓ := by
  obtain ⟨d, hd⟩ : ∃ d, d = r - |x| := ⟨_, rfl⟩
  have hax := abs_lt.2 hx
  have hd0 : 0 < d := by rw [hd]; linarith
  have hsh : ∀ y ∈ Ioo (-d) d, y + x ∈ Ioo (-r) r := fun y hy => abs_lt.1 ((abs_add_le y x).trans_lt (by have := abs_lt.2 hy; linarith))
  have hb : ∀ z ∈ base d, z + (x : ℂ) ∈ base r := fun z hz =>
    ⟨by show 0 ≤ (z + (x : ℂ)).im; rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hz.1,
      (norm_add_le _ _).trans_lt (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith [hz.2])⟩
  have hh : ∀ z ∈ halfDisk d, z + (x : ℂ) ∈ halfDisk r := fun z hz =>
    ⟨by show 0 < (z + (x : ℂ)).im; rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hz.1,
      mem_ball_zero_iff.2 (hb z (half_base hz)).2⟩
  have hadd : Function.Injective fun z : ℂ => z + (x : ℂ) := add_left_injective _
  have hbc : MapsTo (fun z : ℂ => z + (x : ℂ)) (base d) (closure (halfDisk r)) := fun z hz => base_cl le_rfl (hb z hz)
  have hxm := W.mem x hx
  have hhalf : Y.path.run (ν x) ∈ half := up_half (hY.finite _ ⟨hxm.1.1.le, hxm.1.2⟩) (by rw [← hxm.2]; exact hu)
  have SC : SideChart (boundaryPassage k 0 Y.path) σ (ν x) d (fun z => Φ (z + (x : ℂ))) (fun z z' => L (z + (x : ℂ)) (z' + (x : ℂ)))
      (fun z => α (z + (x : ℂ))) (fun y => ν (y + x)) := by
    refine ⟨hd0, W.cont.comp (by fun_prop) hbc, W.inj.comp hadd.injOn hbc, W.diff.comp (by fun_prop) hh, ⟨?_, fun z hz z' hz' hzz => ?_⟩,
      fun z hz => ?_, by simp, W.time.comp (by fun_prop) hsh, fun y hy y' hy' hyy => W.mono (hsh y hy) (hsh y' hy') (by linarith), fun y hy => ?_⟩
    · exact W.pair.1.comp (f := fun q : ℂ × ℂ => (q.1 + (x : ℂ), q.2 + (x : ℂ))) (by fun_prop)
        fun q hq => ⟨hbc hq.1, hbc hq.2.1, fun e => hq.2.2 (hadd e)⟩
    · have := W.pair.2 _ (hbc hz) _ (hbc hz') (hadd.ne hzz)
      simpa [add_sub_add_right_eq_sub] using this
    · refine (W.diag _ (hh z hz)).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · exact ((continuous_id.add continuous_const).tendsto z).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z' hz' using fun e => hz' (hadd e)
    · have := W.mem _ (hsh y hy)
      refine ⟨this.1, ?_⟩
      show Φ ((y : ℂ) + x) = _
      rw [← Complex.ofReal_add]; exact this.2
  obtain ⟨r', hr', h1⟩ := hY.banked _ hxm.1 hhalf σ d _ _ _ _ SC fun z hz => W.up (hh z hz)
  have h2 := h1 0 ⟨by linarith [hr'.1], hr'.1⟩ (r' / 2) ⟨by linarith [hr'.1], by linarith [hr'.1]⟩ (by linarith [hr'.1])
  have h3 : bankHeight k (boundaryPassage k 0 Y.path) σ (fun z z' => L (z + (x : ℂ)) (z' + (x : ℂ))) (fun y => ν (y + x)) 0 (r' / 2) = ℓ := by
    rw [← hℓ (0 + x) (hsh _ ⟨by linarith, hd0⟩) (r' / 2 + x) (hsh _ ⟨by linarith [hr'.1], by linarith [hr'.1, hr'.2]⟩) (by linarith [hr'.1])]
    unfold bankHeight
    simp only [Complex.ofReal_add]
  rw [h3] at h2
  exact ⟨r', hr'.1, by linarith [hr'.2], h2⟩

/-- **The heights in the half-plane, also at contacts.** -/
theorem wall_half (R : Rich k x₀ θ w g Y) (W : Wally Y σ r Φ L α ν)
    (hℓ : ∀ x ∈ Ioo (-r) r, ∀ y ∈ Ioo (-r) r, x < y → bankHeight k (boundaryPassage k 0 Y.path) σ L ν x y = ℓ) :
    ∃ r' ∈ Ioc 0 r, boundaryValue (coordField (hCap r') Φ α (chi k) (fromRoot k x₀ θ g)) (Ioo (-r') r') ℓ := by
  have hY := R.held
  have hr := W.pos
  have h0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
  obtain ⟨τ, T, hτ⟩ := R.rides
  have hI : ∀ x ∈ Ioo (-r) r, ν x ∈ Ico (0 : ℝ) 1 := fun x hx => ⟨(W.mem x hx).1.1.le, (W.mem x hx).1.2⟩
  have hrun : ∀ x ∈ Ioo (-r) r, Φ (x : ℝ) = Y.η (τ (ν x)) := fun x hx => by rw [(W.mem x hx).2, hτ _ (hI x hx)]; rfl
  -- a later time in the open half-plane, and a rational time before
  obtain ⟨x₁, hx₁, h01, hu₁⟩ := W.later hY
  obtain ⟨j, hj1, hj2⟩ := exists_rat_btwn (show (τ (ν 0) : ℝ) < τ (ν x₁) from NNReal.coe_lt_coe.2 (T.mono (hI 0 h0) (hI x₁ hx₁) h01))
  set t := (j : ℝ).toNNReal with ht
  have hj0 : (0 : ℝ) < j := (NNReal.coe_nonneg _).trans_lt hj1
  have htj : (t : ℝ) = j := Real.coe_toNNReal _ hj0.le
  have ht0 : 0 < t := Real.toNNReal_pos.2 hj0
  have ht1 : t < τ (ν x₁) := NNReal.coe_lt_coe.1 (htj ▸ hj2)
  have ht2 : τ (ν 0) < t := NNReal.coe_lt_coe.1 (htj ▸ hj1)
  have hl₁ := T.lt _ (hI x₁ hx₁)
  have htl : (t : ℝ≥0∞) < Y.life := (ENNReal.coe_lt_coe.2 ht1).trans hl₁
  have hoffH := chart_off R.reg ht1 hl₁.le (by rw [← hrun x₁ hx₁]; exact hu₁) W.cont W.up (fun z hz v hv e => by
      obtain ⟨u, hu, rfl⟩ := T.surj v ((ENNReal.coe_le_coe.2 hv).trans_lt htl)
      have h1 : u ≤ ν x₁ := (T.mono.le_iff_le hu (hI x₁ hx₁)).1 (hv.trans ht1.le)
      refine W.off z hz x₁ hx₁ u ⟨hu.1, h1⟩ ?_
      rw [e, hτ u hu]; rfl)
    (base_cl le_rfl (mem_base hx₁)) (hrun x₁ hx₁)
  -- a smaller half disc
  have hcτ : ContinuousAt (fun x => τ (ν x)) 0 := by
    have h1 : ContinuousOn (fun x => τ (ν x)) (Ioo (-r) r) := T.cont.comp W.time hI
    exact h1.continuousAt (Ioo_mem_nhds h0.1 h0.2)
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff.1 (hcτ.eventually (gt_mem_nhds ht2))
  obtain ⟨r₁, hr₁, k1, k2⟩ : ∃ r₁, 0 < r₁ ∧ r₁ ≤ r ∧ r₁ ≤ ε := ⟨min r ε, lt_min hr hε, min_le_left _ _, min_le_right _ _⟩
  have hs : ∀ x ∈ Ioo (-r₁) r₁, x ∈ Ioo (-r) r := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨v, δ, hδ, hv⟩ := some_value R.ord R.reg ht0 htl (R.reads j t rfl ht0 htl) hr₁ (W.cont.mono (base_cl k1)) (W.inj.mono (base_cl k1))
    (W.diff.mono (half_mono k1)) ⟨W.lift.1.mono (half_mono k1), fun z hz => W.lift.2 z (half_mono k1 hz)⟩ (hoffH.mono_left (half_mono k1))
    (fun x hx => ⟨τ (ν x), h1 (by rw [Real.dist_eq, sub_zero]; exact (abs_lt.2 hx).trans_le k2), hrun x (hs x hx)⟩)
    (fun x hx y hy hxy => W.hit hY (hs x hx) (hs y hy) hxy)
  have hδ0 := hδ.1
  -- a wall point in the open half-plane
  obtain ⟨x, hx, hxu⟩ := W.hit hY (x := 0) (y := δ / 2) h0 (hs _ ⟨by linarith [hδ.2], by linarith [hδ.2]⟩) (by linarith)
  have hxδ : x ∈ Ioo (-δ) δ := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hxr : x ∈ Ioo (-r) r := hs x ⟨by linarith [hxδ.1, hδ.2], by linarith [hxδ.2, hδ.2]⟩
  obtain ⟨r₂, hr₂, b1, b2⟩ := W.known hY hℓ hxr hxu
  obtain ⟨r₃, hr₃, b3⟩ := hv x hxδ
  obtain ⟨m, hm, m1, m2⟩ : ∃ m, 0 < m ∧ m ≤ r₂ ∧ m ≤ r₃ := ⟨min r₂ r₃, lt_min hr₂ hr₃.1, min_le_left _ _, min_le_right _ _⟩
  have hsh : ∀ z ∈ halfDisk r₂, z + (x : ℂ) ∈ halfDisk r := fun z hz =>
    ⟨by show 0 < (z + (x : ℂ)).im; rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hz.1,
      mem_ball_zero_iff.2 ((norm_add_le _ _).trans_lt (by
        rw [Complex.norm_real, Real.norm_eq_abs]; linarith [mem_ball_zero_iff.1 hz.2]))⟩
  have hveq : v = ℓ := by
    have hsm : halfDisk m ⊆ halfDisk r₂ := half_mono m1
    have c1 := bv_shrink (U := hWin) m1 (T := fun z => Φ (z + (x : ℂ))) (a := fun z => α (z + (x : ℂ))) (W.diff.comp (by fun_prop) hsh)
      ((W.inj.mono subset_closure).comp (add_left_injective _).injOn hsh) (fun z hz => W.up (hsh z hz)) (W.lift.1.comp (by fun_prop) hsh) b2
    have hVU : hCap m ≤ hCap r₃ := fun z hz => by
      have h1 : z ∈ points (hCap m) := hz
      rw [cap_pts] at h1
      show z ∈ points (hCap r₃)
      rw [cap_pts]; exact half_mono m2 h1
    have c3 : restrictField (hCap m) (coordField (hCap r₃) (fun z => Φ (z + (x : ℂ))) (fun z => α (z + (x : ℂ))) (chi k) (fromRoot k x₀ θ g)) =
        coordField (hCap m) (fun z => Φ (z + (x : ℂ))) (fun z => α (z + (x : ℂ))) (chi k) (fromRoot k x₀ θ g) := by
      have hs3 : ∀ z ∈ points (hCap r₃), z + (x : ℂ) ∈ halfDisk r := fun z hz => by
        rw [cap_pts] at hz
        refine ⟨by show 0 < (z + (x : ℂ)).im; rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hz.1,
          mem_ball_zero_iff.2 ((norm_add_le _ _).trans_lt ?_)⟩
        rw [Complex.norm_real, Real.norm_eq_abs]
        have := abs_lt.2 hxδ
        linarith [mem_ball_zero_iff.1 hz.2, hr₃.2, hδ.2]
      exact N21_2.restrictField_pullAdd hVU (W.diff.comp (by fun_prop) hs3) ((W.inj.mono subset_closure).comp (add_left_injective _).injOn hs3)
        (show MapsTo (fun z => Φ (z + (x : ℂ))) (points (hCap r₃)) (points hWin) from fun z hz => W.up (hs3 z hz)) (continuousOn_const.mul (W.lift.1.comp (by fun_prop) hs3)) _
    exact IGBlueprint.Lib.N59_2.boundary_value_nested_unique hVU c3.symm isOpen_Ioo ⟨0, by linarith, hm⟩ (Ioo_subset_Ioo (by linarith) m2) subset_rfl b3 c1
  obtain ⟨r', hr', h3⟩ := hv 0 ⟨by linarith, hδ0⟩
  refine ⟨r', ⟨hr'.1, by linarith [hr'.2, hδ.2]⟩, ?_⟩
  rw [hveq] at h3
  simpa only [Complex.ofReal_zero, add_zero] using h3

end IGBlueprint.Lib.N79_1Rul.Lau
