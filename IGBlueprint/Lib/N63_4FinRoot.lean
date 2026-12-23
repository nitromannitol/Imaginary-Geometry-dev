import IGBlueprint.Lib.N63_4FinRun
import IGBlueprint.Lib.N63_4FinDefs
import IGBlueprint.Lib.N38_3FinLowFlow
import IGBlueprint.Lib.N38_3FinOwn
import IGBlueprint.Lib.N38_3FinDet
import IGBlueprint.Lib.N9_4FinRat
import IGBlueprint.Lib.N56_3FinStrand
import IGBlueprint.Lib.N57_1FinSpl
import IGBlueprint.Lib.N15_1Back

/-!
# Node 63.4: a chord near its start

`low_path`: the argument of `N38_3FinLow` for a right weight `σ < k/2 - 2`: after a small zero of the gap the chord follows a copy of the
one-sided chord for a while, and hits of the copy are hits of the chord. `rootStep : RootStep`: with the theorem of Miller and Wu for the
copy the chord hits the positive ray near its start in a set of the dimension of the one-sided chord.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open InteractingSLE InteractingSLE.MartChar.RealFlow
open QuantumZipper.RS (CPath canonBM)
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N63_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.ExtMillerWu
open IGBlueprint.Lib.N38_3Fin (first_dead flow_window dd seen gen_cont hitStep ownStep hs_eq ae_transfer Pure)

section

variable {K σ : ℝ} {nL : ℕ} {xL ρL : Fin nL → ℝ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {𝓖 : Filtration ℝ≥0 mΩ} {W V : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ}

/-- The copy, along one path. -/
theorem low_path (h : Lf K σ xL ρL P 𝓖 W V VL B) {p : (ℝ → ℝ) → Prop} {ω : Ω}
    (hp : IsIntegratedSLEPath K xL (fun _ : Fin 1 => (0 : ℝ)) ρL (fun _ : Fin 1 => σ) (W · ω)
      (fun i t => VL i t ω) (fun _ t => V t ω) (B · ω) ⊤) (hw0 : W 0 ω = 0)
    (hcop : ∀ j : ℕ × ℕ, ∃ f, Cop K σ p f ∧
      (V (zt W V (denseSeq ℝ≥0 j.1) 1 ω) ω = W (zt W V (denseSeq ℝ≥0 j.1) 1 ω) ω →
        Fol K σ W VL (zt W V (denseSeq ℝ≥0 j.1) 1 ω) 1 (1 / ((j.2 : ℝ) + 1)) f ω))
    (hsw : ∀ t : ℝ≥0, 0 < t → ∃ x : ℝ, 0 < x ∧ ¬ Alive (wr W ω) x t) :
    ∀ e > 0, ∃ d, p d ∧ ∃ (r₀ r₁ e' : ℝ) (φ : ℝ → ℝ), 0 ≤ r₀ ∧ r₀ < r₁ ∧ r₁ ≤ e ∧ 0 < e' ∧
      StrictMonoOn φ (Ioo r₀ r₁) ∧ LipschitzOnWith 1 φ (Ioo r₀ r₁) ∧ Ioo 0 e' ⊆ φ '' Ioo r₀ r₁ ∧
      ∀ x ∈ Ioo r₀ r₁, φ x ∈ Hs d → x ∈ Hs (wr W ω) := by
  intro e he
  have hwc := h.wrc ω
  have hw0' : wr W ω 0 = 0 := by simp [wr, hw0]
  have hP : Pth (wr W ω) _ _ := pth_of_path (h.Wc ω) (h.Vc ω) hp
  have he2 : 0 < e / 2 := half_pos he
  -- a small time at which the gap closes
  obtain ⟨t', ht', hal'⟩ := alive_open hwc le_rfl (alive_of_forall_lt hwc (y := e / 2) le_rfl fun s hs => by
    rw [le_antisymm hs.2 hs.1, hw0']; exact he2)
  obtain ⟨x₀, hx₀, hna⟩ := hsw ⟨min t' 1, (lt_min ht' one_pos).le⟩ (lt_min ht' one_pos)
  obtain ⟨t₀, ht₀, ht₀le, hna₀, hal₀⟩ := first_dead hwc hw0' hx₀ (lt_min ht' one_pos).le hna
  lift t₀ to ℝ≥0 using ht₀.le
  have hz : V t₀ ω = W t₀ ω := by
    have := gap_zero hP hx₀ ht₀ hna₀ hal₀
    simpa [sub_eq_zero] using this
  have ht₀' : 0 < t₀ := NNReal.coe_pos.1 ht₀
  obtain ⟨q, hq1, hq2⟩ : ∃ q : ℕ, 0 < denseSeq ℝ≥0 q ∧ denseSeq ℝ≥0 q < t₀ := by
    obtain ⟨_, hq, ⟨q, rfl⟩⟩ := (denseRange_denseSeq ℝ≥0).inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.2 ht₀')
    exact ⟨q, hq⟩
  set ε := denseSeq ℝ≥0 q with hε
  set s₁ := zt W V ε 1 ω with hs₁
  have hs₁t : s₁ ≤ t₀ := h.zt_le hq2.le hz
  have hs₁0 : 0 < s₁ := hq1.trans_le (le_zt W V ε 1 ω)
  have ht₀1 : t₀ ≤ ε + 1 := by
    have : t₀ ≤ 1 := NNReal.coe_le_coe.1 (ht₀le.trans (min_le_right _ _))
    exact this.trans le_add_self
  have hs₁z : V s₁ ω = W s₁ ω := h.zt_zero hq2.le ht₀1 hz
  have hals₁ : Alive (wr W ω) (e / 2) s₁ :=
    hal'.mono ((NNReal.coe_le_coe.2 hs₁t).trans (ht₀le.trans (min_le_left _ _)))
  -- the other marks stay away for a while
  have hroom := fun i => left_room h.xn hp hs₁0 hs₁z i
  obtain ⟨m, hm, hmi⟩ : ∃ m : ℝ, 0 < m ∧ ∀ i, m < W s₁ ω - VL i s₁ ω := by
    rcases isEmpty_or_nonempty (Fin nL) with he | hne
    · exact ⟨1, one_pos, fun i => he.elim i⟩
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_min fun i => W s₁ ω - VL i s₁ ω
      exact ⟨_, half_pos (sub_pos.2 (hroom i₀)), fun i =>
        (half_lt_self (sub_pos.2 (hroom i₀))).trans_le (hi₀ i)⟩
  have hev : ∀ᶠ s in 𝓝 s₁, ∀ i, m < W s ω - VL i s ω := eventually_all.2 fun i =>
    (((h.Wc ω).sub (h.Lc i ω)).tendsto s₁).eventually_const_lt (hmi i)
  obtain ⟨η, hη, hb⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hm
  set S : ℝ≥0 := ⟨min (η / 2) 1, (lt_min (half_pos hη) one_pos).le⟩ with hS
  have hS0 : 0 < S := lt_min (half_pos hη) one_pos
  have hS1 : S ≤ 1 := NNReal.coe_le_coe.1 (min_le_right _ _)
  have hgap : ∀ t ≤ S, ∀ i, 1 / ((n : ℝ) + 1) ≤ W (s₁ + t) ω - VL i (s₁ + t) ω := fun t ht i => by
    refine hn.le.trans (hb (y := s₁ + t) ?_ i).le
    have h1 : (t : ℝ) ≤ η / 2 := (NNReal.coe_le_coe.2 ht).trans (min_le_left _ _)
    rw [NNReal.dist_eq, NNReal.coe_add, add_sub_cancel_left, abs_of_nonneg t.coe_nonneg]
    linarith
  obtain ⟨f, ⟨hpf, hdc, hsf⟩, hF⟩ := hcop (q, n)
  have hd : ∀ s ∈ Icc (0 : ℝ) S, cDr K σ f s = wr W ω (s₁ + s) - wr W ω s₁ := fun s hs => by
    have h4 := hF hs₁z S hS1 hgap s.toNNReal (Real.toNNReal_le_iff_le_coe.2 hs.2)
    rw [cDr, ← h4, wr, wr, Real.toNNReal_add s₁.coe_nonneg hs.1, Real.toNNReal_coe]
  obtain ⟨x₁, hx₁, hna₁⟩ := hsf S hS0
  have hTs₁ : V (s₁ : ℝ).toNNReal ω - W (s₁ : ℝ).toNNReal ω = 0 := by rw [Real.toNNReal_coe, hs₁z, sub_self]
  obtain ⟨r₀, r₁, h0, h01, h1e, hup, h1x, h1p, hmono, hlip, himg⟩ :=
    flow_window hP hw0' s₁.coe_nonneg hTs₁ he2 hals₁ hx₁
  refine ⟨cDr K σ f, hpf, r₀, r₁, _, _, h0, h01, by linarith, h1p, hmono.mono fun x hx => hx.1,
    hlip.mono fun x hx => hx.1, himg, fun x hx hxH => ⟨h0.trans_lt hx.1, fun y hxy => ?_⟩⟩
  obtain ⟨s, h2, h3⟩ := hxH.2 _ (hmono hx.1 (hx.1.trans hxy) hxy)
  have hmin : (0 : ℝ) ≤ min s S := NNReal.coe_nonneg _
  have hd' : ∀ r ∈ Icc (0 : ℝ) (min s S : ℝ≥0), cDr K σ f r = wr W ω (s₁ + r) - wr W ω s₁ := fun r hr =>
    hd r ⟨hr.1, hr.2.trans (NNReal.coe_le_coe.2 (min_le_right _ _))⟩
  refine ⟨s₁ + min s S, ?_, ?_⟩
  · rw [NNReal.coe_add, alive_shift hwc hdc s₁.coe_nonneg (NNReal.coe_nonneg _) (hup y (hx.1.trans hxy)) hd']
    exact h2.mono (NNReal.coe_le_coe.2 (min_le_left _ _))
  · rw [NNReal.coe_add, alive_shift hwc hdc s₁.coe_nonneg (NNReal.coe_nonneg _) (hup x hx.1) hd']
    intro h5
    rcases min_choice s S with h6 | h6
    · rw [h6] at h5; exact h3 h5
    · rw [h6] at h5
      exact hna₁ (h5.of_le hdc ((hmono hx.1 h01 hx.2).le.trans h1x) S.coe_nonneg)

end

/-- The curve of a stage up to a small time lies in the stub of the curve. -/
theorem seen_stub {a : Stage} (ha : a ∈ StrongMarkov.GoodSt) {r : ℝ} (hr : 0 < r) :
    ∃ T : ℝ≥0, 0 < T ∧ seen a.η T ⊆ (a.path.stub r).realTrace := by
  obtain ⟨hg, hl, -, -⟩ := ha
  have hc : Continuous a.η := gen_cont (by have := hg.1; rwa [hl] at this)
  have h0 : a.η 0 = 0 := by
    have := hg.1.1
    rw [this]
  have hgood := PathMeasurable.good_of_generated hg
  have hraw : ∀ u : unitInterval, PathMeasurable.raw a u = a.fromTime u := fun u => by
    rw [PathMeasurable.raw_apply, ite_eq_left hgood]
  have hr0 : PathMeasurable.raw a 0 = pt 0 := by
    rw [hraw]; simp [Stage.fromTime, h0]
  have hr1 : PathMeasurable.raw a 1 = pole := by
    rw [hraw]; simp [Stage.fromTime, Stage.endPoint, hl]
  have hL : 0 < Curve.clock (PathMeasurable.raw a) 1 := N15_1.clock_pos_of (by
    rw [hr0, hr1]; exact OnePoint.coe_ne_infty _)
  have hrun := N4_5ZF.run_Phi_raw hg hL
  have hst : a.path.start = pt 0 := by
    have := hrun 0
    rw [N4_3Rep.Phi_zero _ hL, hr0] at this
    exact this
  have hopen : ∀ᶠ t in 𝓝 (0 : ℝ≥0), pt (a.η t) ∈ sBall (pt 0) r := by
    have h1 : Continuous fun t => pt (a.η t) := OnePoint.continuous_coe.comp hc
    refine h1.tendsto 0 |>.eventually_mem ?_
    rw [h0]
    exact (N57_1Fin.isOpen_sBall r).mem_nhds (N57_1Fin.zero_sBall hr)
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 hopen
  refine ⟨⟨δ/2, (half_pos hδ).le⟩, half_pos hδ, ?_⟩
  rintro x ⟨t, ht, hx⟩
  have ht' : (t : ℝ) ≤ δ/2 := ht
  have ht0 : (0:ℝ) ≤ t := t.2
  set u : unitInterval := ⟨t/(1+t), by positivity, by rw [div_le_one (by positivity)]; linarith⟩ with hu
  have hu1 : (u : ℝ) < 1 := by
    show (t:ℝ)/(1+t) < 1
    rw [div_lt_one (by positivity)]; linarith
  have hut : (u : ℝ)/(1-u) = t := by
    show (t:ℝ)/(1+t)/(1-(t:ℝ)/(1+t)) = t
    field_simp; ring
  have hux : PathMeasurable.raw a u = realPt x := by
    rw [hraw, Stage.fromTime, ite_eq_left hu1, hut, Real.toNNReal_coe, hx]; rfl
  show realPt x ∈ (a.path.stub r).trace
  rw [show a.path.stub r = a.path.through (sBall a.path.start r)ᶜ from rfl, N6_3Fin.trace_through]
  refine ⟨N4_3Rep.Phi (PathMeasurable.raw a) u, ⟨(N4_3Rep.Phi _ u).2.1, ?_⟩, (hrun u).trans hux⟩
  refine le_csInf ⟨1, mem_insert _ _⟩ ?_
  rintro s (rfl | ⟨hsI, hs⟩)
  · exact (N4_3Rep.Phi _ u).2.2
  · by_contra! hlt
    obtain ⟨v, hv⟩ := N4_3Rep.Phi_surj (PathMeasurable.raw a) hL ⟨s, hsI⟩
    have hvu : v < u := by
      by_contra! h1
      have h2 := N4_3Rep.Phi_mono (PathMeasurable.raw a) h1
      rw [hv] at h2
      exact absurd (show (N4_3Rep.Phi (PathMeasurable.raw a) u : ℝ) ≤ s from h2) (not_le.2 hlt)
    have hvu' : (v : ℝ) < u := hvu
    have h3 : a.path.run s = PathMeasurable.raw a v := by
      rw [← hrun v, hv]
    have hv1 : (v:ℝ) < 1 := hvu'.trans hu1
    rw [h3, hst, hraw, Stage.fromTime, ite_eq_left hv1] at hs
    refine hs (hb ?_)
    have hq0 : (0:ℝ) ≤ v/(1-v) := div_nonneg v.2.1 (by linarith)
    have hq : (v:ℝ)/(1-v) ≤ t := by
      rw [← hut]
      exact div_le_div₀ u.2.1 hvu'.le (by linarith) (by linarith)
    rw [NNReal.dist_eq, Real.coe_toNNReal _ hq0, NNReal.coe_zero, sub_zero, abs_of_nonneg hq0]
    linarith

/-- **A chord near its start.** -/
theorem rootStep : RootStep := by
  intro k ρ σ hk hρ hσ hc ha
  obtain ⟨e, 𝓖, W, V, VL, B, X, hstd, hP, h, hX, hlaw, hall⟩ := exists_run hk hρ hσ (by unfold avoid at ha; exact ha)
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure CPath, IsBrownianReal canonBM μ := ⟨_, (exists_wiener hk hσ ha).choose_spec.1⟩
  have hborel : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have hw : (Word.adjacent ρ σ).ordered := (ExtWangWuLevel.legal_adjacent hρ hσ).1
  have hpath : AEMeasurable Stage.path (stageLaw k (.adjacent ρ σ)) := PathMeasurable.aemeasurable_path hk hw
  have hmap : adjLaw k ρ σ = (stageLaw k (.adjacent ρ σ)).map Stage.path := rfl
  have hkey : ∀ᵐ ω ∂e.law, Root (dd k σ) (X ω).path := by
    filter_upwards [hall, h.ev.2.2.2.2, ae_copies h ha (ownStep k σ hk hσ hc ha) hμ] with ω ⟨h1, h2, h3⟩ h5 h6 r hr s hs
    have e1 : wr W ω = fun s => (X ω).W s.toNNReal := funext fun s => (h2 _).symm
    have hw0 : W 0 ω = 0 := by rw [← h2]; exact h1.2.2.2
    obtain ⟨T, hT, hT2⟩ := seen_stub h1 hr
    obtain ⟨x₁, hx₁, hna⟩ := h3 T hT
    obtain ⟨d, hd, r₀, r₁, e', φ, h01, -, hre, he', -, hφ, him, hφH⟩ :=
      low_path h h5 hw0 h6 h3 (min s x₁) (lt_min hs hx₁)
    set S := {x ∈ Ioo r₀ r₁ | φ x ∈ Hs d} with hS
    have h7 : Hs d ∩ Iio e' ⊆ φ '' S := by
      rintro y ⟨hy, hye⟩
      obtain ⟨x, hx, rfl⟩ := him (show y ∈ Ioo 0 e' from ⟨hy.1, hye⟩)
      exact ⟨x, ⟨hx, hy⟩, rfl⟩
    have hgen : IsGeneratingTrace (X ω).W ⊤ (X ω).η := by have := h1.1.1; rwa [h1.2.1] at this
    have hhit := (hitStep _ _ h1.2.2.1.1 h1.2.2.2 hgen).2
    calc dd k σ ≤ dimH (Hs d ∩ Iio e') := hd.2 e' he'
      _ ≤ dimH (φ '' S) := dimH_mono h7
      _ ≤ dimH S := (hφ.mono fun x hx => hx.1).dimH_image_le
      _ ≤ _ := dimH_mono fun x hx => by
        have h8 := hφH x hx.1 hx.2
        rw [e1] at h8 hna
        exact ⟨hT2 (hhit x x₁ T h8 (hx.1.2.trans_le (hre.trans (min_le_right _ _))) hna), h8.1,
          hx.1.2.trans_le (hre.trans (min_le_left _ _))⟩
  rw [hmap]
  obtain ⟨g, hg, hge⟩ := hpath
  rw [Measure.map_congr hge, ← hlaw, Measure.map_map hg hX]
  refine ae_transfer (hg.comp hX) ?_
  have h9 := ae_of_ae_map hX.aemeasurable (hlaw.symm ▸ hge)
  filter_upwards [hkey, h9] with ω h10 h11
  show Root _ (g (X ω))
  rw [← h11]; exact h10

end IGBlueprint.Lib.N63_4Fin
