import IGBlueprint.Lib.N65_3FinCnf
import IGBlueprint.Lib.N62_5FinCor
import IGBlueprint.Lib.N62_7FinGeoA
import IGBlueprint.Lib.N62_7FinWnd

/-!
# Node 65.3: the chart of the opened slit at a corner

A stem `A` lands at the real point `x`; `f` is a chart of the half-plane which is good up to the reals near `x`. `stem_cht`: the composition
of `f` with the map which opens the slit is a half disc chart at each of the two corners. On one side of the corner it runs along the stem, on the
other side along the reals near `x`. `wall_upper`: a flattening of the wall `f(ℝ)` near `x` sends the half disc to one side.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin
open IGBlueprint.Lib.N59_2Fin (hf ext pt_mem_closure)
open IGBlueprint.Lib.N62_7Fin (Slit dropped)
open IGBlueprint.Lib.N29_8Fin (NearId SecArg)

/-- The half-plane and the reals near `x`. -/
def near (x δ : ℝ) : Set ℂ := H ∪ Complex.ofReal '' Ioo (x - δ) (x + δ)

/-- A chart of the half-plane which is good up to the reals near `x`. -/
structure Land (U : Window) (f : ℂ → ℂ) (β : ℂ → ℝ) (x δ : ℝ) : Prop where
  pos : 0 < δ
  cont : ContinuousOn f (near x δ)
  inj : InjOn f (near x δ)
  diff : DifferentiableOn ℂ f H
  maps : MapsTo f H (points U)
  lift : Lift H f β

/-- The passage `P` runs along the image of the reals near `x`, with the half-plane on its side `σ`. -/
structure Wall (f : ℂ → ℂ) (P : Passage) (σ : Side) (x δ : ℝ) (b : ℝ → ℝ) : Prop where
  cont : ContinuousOn b (Ioo (x - δ) (x + δ))
  mono : StrictMonoOn (fun y => σ.opp.sign * b y) (Ioo (x - δ) (x + δ))
  mem : ∀ y ∈ Ioo (x - δ) (x + δ), b y ∈ P.I ∧ f (y : ℝ) = P.pos (b y)

variable {U : Window} {f : ℂ → ℂ} {β : ℂ → ℝ} {x δ : ℝ} {P : Passage} {σ : Side} {b : ℝ → ℝ}

theorem closure_half {r : ℝ} {z : ℂ} (hz : z ∈ closure (halfDisk r)) : 0 ≤ z.im ∧ ‖z‖ ≤ r := by
  have h1 : closure (halfDisk r) ⊆ {z : ℂ | 0 ≤ z.im} ∩ closedBall 0 r := by
    refine closure_minimal (fun z hz => ⟨le_of_lt (show (0:ℝ) < z.im from hz.1), ball_subset_closedBall hz.2⟩) ?_
    exact (isClosed_le continuous_const Complex.continuous_im).inter isClosed_closedBall
  exact ⟨(h1 hz).1, by simpa using (h1 hz).2⟩

theorem near_of {w : ℂ} (h0 : 0 ≤ w.im) (h1 : ‖w - x‖ < δ) : w ∈ near x δ := by
  rcases h0.lt_or_eq with h | h
  · exact Or.inl h
  · right
    have e : w = ((w.re : ℝ) : ℂ) := Complex.ext rfl h.symm
    refine ⟨w.re, ?_, e.symm⟩
    rw [e, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at h1
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

/-- **A flattening of the wall sends the half-plane near `x` to one side.** -/
theorem wall_upper (hL : Land U f β x δ) (hW : Wall f P σ x δ b) {F : Flattening} (hF : F.straight P (b x)) :
    ∃ r > 0, ∀ z ∈ base r, 0 ≤ σ.opp.sign * (F.F (f (x + z))).im ∧ (0 < z.im → 0 < σ.opp.sign * (F.F (f (x + z))).im) := by
  obtain ⟨h1, h2, N, hN, h3, h4⟩ := hF
  have hδ := hL.pos
  have hx : x ∈ Ioo (x - δ) (x + δ) := ⟨by linarith, by linarith⟩
  -- the chart at the point
  have hr1 : 0 < δ / 2 := by linarith
  have hn : ∀ z ∈ closure (halfDisk (δ / 2)), (x : ℂ) + z ∈ near x δ := fun z hz => by
    obtain ⟨a1, a2⟩ := closure_half hz
    exact near_of (by simpa using a1) (by rw [add_sub_cancel_left]; linarith)
  have hup : ∀ z ∈ halfDisk (δ / 2), (x : ℂ) + z ∈ H := fun z hz => by
    show 0 < ((x : ℂ) + z).im
    have : 0 < z.im := hz.1
    simpa using this
  have hLf : Lift (halfDisk (δ / 2)) (fun z => f (x + z)) (fun z => β (x + z)) := by
    have := N14_1.lift_comp_on (N26_2.isOpen_halfDisk (δ / 2)) QuantumZipper.isOpen_H hL.diff (g := fun z : ℂ => (x : ℂ) + z) (b := fun _ => 0)
      (by fun_prop) hup hL.lift ⟨continuousOn_const, fun z _ => by
        have : deriv (fun z : ℂ => (x : ℂ) + z) z = 1 := by simp
        rw [this]; exact ⟨one_ne_zero, by simp [cis]⟩⟩
    simpa [Function.comp_def] using this
  obtain ⟨L, hP, -⟩ := exists_lift hr1 (hL.cont.comp (by fun_prop) hn) (fun z hz w hw e => add_left_cancel (hL.inj (hn z hz) (hn w hw) e))
    (hL.diff.comp (by fun_prop) hup) hLf
  have hbc : ∀ {r}, r ≤ δ / 2 → base r ⊆ closure (halfDisk (δ / 2)) := fun {r} hr z hz => N27_6Fin.mem_clHalf hz.1 (hz.2.trans_le hr)
  -- the times are in `N`
  obtain ⟨r, hr, hr2, hrN⟩ : ∃ r > 0, r ≤ δ / 2 ∧ ∀ y ∈ Ioo (-r) r, b (x + y) ∈ N := by
    have h5 := (hW.cont.continuousAt (Ioo_mem_nhds hx.1 hx.2)).eventually hN
    obtain ⟨e, he, h6⟩ := Metric.eventually_nhds_iff.1 h5
    refine ⟨min e (δ / 2), lt_min he hr1, min_le_right _ _, fun y hy => h6 ?_⟩
    rw [Real.dist_eq, add_sub_cancel_left, abs_lt]
    exact ⟨by linarith [hy.1, min_le_left e (δ / 2)], hy.2.trans_le (min_le_left _ _)⟩
  have hin : ∀ y ∈ Ioo (-r) r, x + y ∈ Ioo (x - δ) (x + δ) := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hpos : ∀ y ∈ Ioo (-r) r, f ((x : ℂ) + (y : ℝ)) = P.pos (b (x + y)) := fun y hy => by
    rw [← (hW.mem _ (hin y hy)).2]; push_cast; rfl
  set G : ℂ → ℂ := fun z => (σ.opp.sign : ℂ) * F.F (f (x + z)) with hG
  have gim : ∀ z, (G z).im = σ.opp.sign * (F.F (f (x + z))).im := fun z => Complex.im_ofReal_mul _ _
  have gre : ∀ z, (G z).re = σ.opp.sign * (F.F (f (x + z))).re := fun z => Complex.re_ofReal_mul _ _
  have hc0 : ContinuousOn (fun z : ℂ => f (x + z)) (closure (halfDisk (δ / 2))) := hL.cont.comp (by fun_prop) hn
  have hPL := pairLift_sign (N27_3Fin.pairLift_mono (N27_3Fin.pairLift_comp hP hc0 h1 (mapsTo_univ _ _)) (hbc hr2)) σ.opp
  have hre : ∀ y ∈ Ioo (-r) r, (G (y : ℝ)).im = 0 := fun y hy => by
    rw [gim, hpos y hy, h4 _ (hrN y hy), mul_zero]
  have hGc : ContinuousOn G (base r) := continuousOn_const.mul (F.F.continuous.comp_continuousOn (hc0.mono (hbc hr2)))
  have hm : StrictMonoOn (fun y : ℝ => (G y).re) (Ioo (-r) r) := fun y hy z hz hyz => by
    have h5 := hW.mono (hin y hy) (hin z hz) (by linarith)
    simp only [gre, hpos y hy, hpos z hz]
    cases σ <;> simp only [Side.opp, Side.sign] at h5 ⊢
    · have := h3 (hrN y hy) (hrN z hz) (by linarith)
      simp only at this; linarith
    · have := h3 (hrN z hz) (hrN y hy) (by linarith)
      simp only at this; linarith
  have hx0 : f ((x : ℂ) + 0) = P.pos (b x) := by have := hpos 0 ⟨by linarith, hr⟩; simpa using this
  obtain ⟨m, -, r', hr', h5⟩ := half_turn hr hPL hGc (by show (σ.opp.sign : ℂ) * F.F (f ((x : ℂ) + 0)) = 0; rw [hx0, h2, mul_zero]) hre hm
  refine ⟨r', hr'.1, fun z hz => ?_⟩
  have h6 : 0 < z.im → 0 < (G z).im := (h5 z hz).1
  rw [gim] at h6
  refine ⟨?_, h6⟩
  rcases hz.1.lt_or_eq with h | h
  · exact (h6 h).le
  · have e : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl h.symm
    have h7 := hz.2
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_lt] at h7
    have h8 := hre z.re ⟨by linarith [h7.1, hr'.2], by linarith [h7.2, hr'.2]⟩
    rw [← e, gim] at h8
    exact h8.ge

/-- The map which opens the slit, from the corner `ς`. -/
def opened (A : Curve) (e : Side → ℝ) (ς : Side) (z : ℂ) : ℂ := hf A ((e ς : ℂ) + z)

/-- The chart at the corner. -/
structure Corner (U : Window) (f : ℂ → ℂ) (β : ℂ → ℝ) (A : Curve) (e : Side → ℝ) (p x δ : ℝ) (ς : Side) (r : ℝ) (L : ℂ → ℂ → ℝ) : Prop where
  cht : Cht U r (fun z => f (opened A e ς z)) L fun z => β (opened A e ς z) + A.hydroArg ((e ς : ℂ) + z)
  cont : ContinuousOn (opened A e ς) (base r)
  zero : opened A e ς 0 = x
  near : ∀ z ∈ base r, 0 ≤ (opened A e ς z).im ∧ ‖opened A e ς z - x‖ < δ
  real : ∀ y ∈ seg ς r, opened A e ς (y : ℝ) = ((opened A e ς (y : ℝ)).re : ℝ)
  mono : StrictMonoOn (fun y : ℝ => (opened A e ς (y : ℝ)).re) (seg ς r)
  stem : ∀ y : ℝ, ς.opp.sign * y ∈ Ioo 0 r → e ς + y ∈ uIoo p (e ς)

theorem corner_cht {A : Curve} {z₀ : ℂ} {e : Side → ℝ} {p : ℝ} (S : Slit A z₀ x e p) (hN : NearId (hf A)) (hA : Lift H (hf A) A.hydroArg)
    (hL : Land U f β x δ) (ς : Side) : ∃ r > 0, ∃ L, Corner U f β A e p x δ ς r L := by
  have hδ := hL.pos
  have hmid := S.mid
  have hge : ∀ {z : ℂ}, 0 ≤ z.im → 0 ≤ ((e ς : ℂ) + z).im := fun hz => by simpa using hz
  have hdist : 0 < |e ς - p| := abs_pos.2 (sub_ne_zero.2 (by cases ς; exacts [hmid.1.ne, hmid.2.ne']))
  have hz0 : opened A e ς 0 = x := by
    have h1 : A.hydroChart (realPt (e ς)) = realPt x := (S.corner _).2 (by cases ς; exacts [Or.inl rfl, Or.inr rfl])
    rw [S.f_real] at h1
    have h2 := pt_inj h1
    show hf A ((e ς : ℂ) + 0) = x
    rw [add_zero]; exact h2
  have hcont : ContinuousOn (opened A e ς) {z | 0 ≤ z.im} := S.cont.comp (by fun_prop) fun z hz => hge hz
  obtain ⟨r₀, hr₀, h0⟩ : ∃ r₀ > 0, ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < r₀ → ‖opened A e ς z - x‖ < δ := by
    obtain ⟨r₀, hr₀, h1⟩ := Metric.continuousWithinAt_iff.1 (hcont 0 (by simp)) δ hδ
    refine ⟨r₀, hr₀, fun z hz hr => ?_⟩
    have := h1 hz (by simpa using hr)
    rwa [hz0, dist_eq_norm] at this
  set r := min (r₀ / 2) (|e ς - p| / 2) with hr
  have hr0 : 0 < r := lt_min (by linarith) (by linarith)
  have hr1 : r < r₀ := (min_le_left _ _).trans_lt (by linarith)
  have hr2 : r < |e ς - p| := (min_le_right _ _).trans_lt (by linarith)
  have him : ∀ z : ℂ, 0 ≤ z.im → 0 ≤ (opened A e ς z).im := fun z hz => by
    have h1 := S.mapsTo (pt_mem_closure (hge hz))
    rw [S.f_pt (hge hz)] at h1
    exact N1_1.mem_closure_half h1
  have hnear : ∀ z ∈ closure (halfDisk r), opened A e ς z ∈ near x δ := fun z hz => by
    obtain ⟨a1, a2⟩ := closure_half hz
    exact near_of (him z a1) (h0 z a1 (a2.trans_lt hr1))
  have hup : ∀ z ∈ halfDisk r, (e ς : ℂ) + z ∈ H := fun z hz => by
    show 0 < ((e ς : ℂ) + z).im
    have : 0 < z.im := hz.1
    simpa using this
  have hHm : MapsTo (hf A) H H := fun v hv => (S.ext_sub_H (S.bij.mapsTo hv)).1
  have hbc : base r ⊆ closure (halfDisk r) := fun z hz => N27_6Fin.mem_clHalf hz.1 hz.2
  have hinj : InjOn (opened A e ς) (closure (halfDisk r)) := fun z hz w hw h => by
    have key : ∀ z ∈ closure (halfDisk r), pt ((e ς : ℂ) + z) ∈ closure half \ realPt '' dropped p (e ς.opp) (e ς.opp) := fun z hz => by
      obtain ⟨a1, a2⟩ := closure_half hz
      refine ⟨pt_mem_closure (hge a1), ?_⟩
      rintro ⟨v, hv, h⟩
      have h1 : (v : ℂ) = (e ς : ℂ) + z := pt_inj h
      have h2 : z = ((v - e ς : ℝ) : ℂ) := by push_cast; rw [h1]; ring
      rw [h2, Complex.norm_real, Real.norm_eq_abs] at a2
      have h3 : v ∈ uIcc p (e ς.opp) := by
        rcases hv with h | h
        · exact h.1
        · rw [mem_singleton_iff.1 h]; exact right_mem_uIcc
      cases ς <;> simp only [Side.opp] at h3
      · rw [uIcc_of_le hmid.2.le] at h3
        rw [abs_of_neg (by linarith [hmid.1])] at hr2
        rw [abs_le] at a2
        linarith [h3.1, a2.2]
      · rw [uIcc_of_ge hmid.1.le] at h3
        rw [abs_of_pos (by linarith [hmid.2])] at hr2
        rw [abs_le] at a2
        linarith [h3.2, a2.1]
    have h1 := (N62_7Fin.geomStep A z₀ x e p S).2.2 ς.opp ς.opp (key z hz) (key w hw) (by
      rw [S.f_pt (hge (closure_half hz).1), S.f_pt (hge (closure_half hw).1)]; exact congrArg pt h)
    exact add_left_cancel (pt_inj h1)
  have hgd : DifferentiableOn ℂ (opened A e ς) (halfDisk r) := hN.diff.comp (by fun_prop) hup
  have hgm : MapsTo (opened A e ς) (halfDisk r) H := fun z hz => hHm (hup z hz)
  have hl1 : Lift (halfDisk r) (opened A e ς) (fun z => A.hydroArg ((e ς : ℂ) + z)) := by
    have := N14_1.lift_comp_on (N26_2.isOpen_halfDisk r) QuantumZipper.isOpen_H hN.diff (g := fun z : ℂ => (e ς : ℂ) + z) (b := fun _ => 0)
      (by fun_prop) hup hA ⟨continuousOn_const, fun z _ => by
        have : deriv (fun z : ℂ => (e ς : ℂ) + z) z = 1 := by simp
        rw [this]; exact ⟨one_ne_zero, by simp [cis]⟩⟩
    simp only [add_zero] at this
    exact this
  have hl2 := N14_1.lift_comp_on (N26_2.isOpen_halfDisk r) QuantumZipper.isOpen_H hL.diff hgd hgm hL.lift hl1
  have hcl : ContinuousOn (opened A e ς) (closure (halfDisk r)) := hcont.mono fun z hz => (closure_half hz).1
  have hfc := hL.cont.comp hcl hnear
  have hfi : InjOn (fun z => f (opened A e ς z)) (closure (halfDisk r)) := fun z hz w hw h => hinj hz hw (hL.inj (hnear z hz) (hnear w hw) h)
  obtain ⟨L, hP, hD⟩ := exists_lift hr0 hfc hfi (hL.diff.comp hgd hgm) hl2
  have hreal : ∀ y : ℝ, ς.sign * y ∈ Ioo 0 r → e ς + y ∉ Icc (e .left) (e .right) := fun y hy h => by
    cases ς <;> simp only [Side.sign] at hy <;> linarith [h.1, h.2, hy.1]
  have hval : ∀ y : ℝ, opened A e ς (y : ℝ) = hf A ((e ς + y : ℝ) : ℂ) := fun y => by unfold opened; push_cast; rfl
  have hreal' : ∀ y ∈ seg ς r, opened A e ς (y : ℝ) = ((opened A e ς (y : ℝ)).re : ℝ) := fun y hy => by
    rcases (show ς.sign * y ∈ Ico 0 r from hy).1.lt_or_eq with h | h
    · rw [hval]; exact (S.out_real (hreal y ⟨h, hy.2⟩)).2
    · have : y = 0 := by cases ς <;> simp only [Side.sign] at h <;> linarith
      rw [this, Complex.ofReal_zero, hz0, Complex.ofReal_re]
  obtain ⟨Λ, hΛ⟩ := hN.exists_secArg
  have hsec : ∀ a b : ℝ, (∀ t ∈ Ioo a b, t ∉ Icc (e .left) (e .right)) → StrictMonoOn (fun t : ℝ => (hf A t).re) (Ioo a b) := fun a b h =>
    (N43_3Fin.Rst.outer hN hHm hΛ fun t ht => by rw [(S.out_real (h t ht)).2]; simp).1
  refine ⟨r, hr0, L, ⟨hr0, hfc.mono hbc, hfi.mono hbc, hL.diff.comp hgd hgm, N27_3Fin.pairLift_mono hP hbc, hD, hL.maps.comp hgm⟩,
    hcl.mono hbc, hz0, fun z hz => ⟨him z hz.1, h0 z hz.1 (hz.2.trans hr1)⟩, hreal', fun y hy w hw hyw => ?_, fun y hy => ?_⟩
  · have a1 : ς.sign * y ∈ Ico 0 r := hy
    have a2 : ς.sign * w ∈ Ico 0 r := hw
    simp only [hval]
    have hc : ((hf A ((e ς : ℝ) : ℂ))).re = x := by have := congrArg Complex.re hz0; simpa [opened] using this
    cases ς <;> simp only [Side.sign] at a1 a2
    · rcases (show w ≤ 0 by linarith [a2.1]).lt_or_eq with h | h
      · exact hsec (e .left - r) (e .left) (fun t ht h => by linarith [h.1, ht.2]) ⟨by linarith [a1.2], by linarith⟩
          ⟨by linarith [a2.2], by linarith⟩ (by linarith)
      · rw [h, add_zero, hc]; exact S.re_out.1 (by linarith)
    · rcases (show 0 ≤ y by linarith [a1.1]).lt_or_eq with h | h
      · exact hsec (e .right) (e .right + r) (fun t ht h => by linarith [h.2, ht.1]) ⟨by linarith, by linarith [a1.2]⟩
          ⟨by linarith, by linarith [a2.2]⟩ (by linarith)
      · rw [← h, add_zero, hc]; exact S.re_out.2 (by linarith)
  · cases ς <;> simp only [Side.opp, Side.sign] at hy
    · rw [abs_of_neg (by linarith [hmid.1])] at hr2
      rw [uIoo_of_gt hmid.1]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    · rw [abs_of_pos (by linarith [hmid.2])] at hr2
      rw [uIoo_of_lt hmid.2]; exact ⟨by linarith [hy.2], by linarith [hy.1]⟩

end IGBlueprint.Lib.N65_3Fin
