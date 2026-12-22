import IGBlueprint.Lib.N27_3SlitChartDefs
import IGBlueprint.Lib.N27_3ArmOwn
import IGBlueprint.Lib.N27_3ReflectJoint
import IGBlueprint.Lib.N27_3_SlitRead
import IGBlueprint.Lib.N27_3_SlitCover
import IGBlueprint.Lib.N27_3_SlitForce
import IGBlueprint.Lib.N27_3_SlitSegment
import IGBlueprint.Lib.N27_1CapChart

/-!
# The slit transition of node 27.3

A countable list of opening coordinates and nests carries the ray of any stage to the
slit chart near a tip.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Function Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3
open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N5_2 IGBlueprint.Lib.N27_4
open IGBlueprint.Lib.N27_1.Q025 IGBlueprint.Lib.N27_1.Q025.Items
open IGBlueprint.Lib.N30_2Around (points_around)

variable {k : ℝ}

private theorem points_of_onSphere {A B : Window} (h : onSphere A ⊆ onSphere B) :
    points A ⊆ points B := by
  intro z hz
  obtain ⟨w, hw, hwz⟩ := h (mem_image_of_mem pt hz)
  exact OnePoint.coe_injective hwz ▸ hw

private theorem slit_bare_marks : Word.bare.marks = {0} := by
  have h1 : IsEmpty (Fin Word.bare.left.length) := inferInstanceAs (IsEmpty (Fin 0))
  have h2 : IsEmpty (Fin Word.bare.right.length) := inferInstanceAs (IsEmpty (Fin 0))
  show insert (0 : ℝ) (range Word.bare.xL ∪ range Word.bare.xR) = {0}
  rw [range_eq_empty, range_eq_empty, union_empty, insert_empty_eq]

private theorem slit_bare_heights (k x : ℝ) :
    Word.bare.heights k x = if x < 0 then -lam k else lam k := by
  have h1 : IsEmpty (Fin Word.bare.left.length) := inferInstanceAs (IsEmpty (Fin 0))
  have h2 : IsEmpty (Fin Word.bare.right.length) := inferInstanceAs (IsEmpty (Fin 0))
  unfold Word.heights InteractingSLE.forceBoundaryData
  simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.sum_empty, add_zero, mul_one]
  rfl

/-- Countably many opening coordinates with listed nests. -/
private theorem slit_listing : ∃ L : Listing, ∀ (n : ℚ × ℚ) (r x : ℚ), ∀ M ∈ listedNests,
    ∃ i, L i = (((⟨n.1, n.2⟩ : ℂ), (r : ℝ), (x : ℝ)), M) := by
  have hid : CollarMap id 1 :=
    ⟨differentiableOn_id, rfl, mapsTo_id H, injOn_id _, fun a _ b _ h => by simpa using h,
      fun t _ => ⟨by simp, 1, one_pos, by simp⟩⟩
  obtain ⟨M₀, hM₀, -⟩ := long_cap_coverage hid one_pos le_rfl (K := ∅) isCompact_empty (by simp)
  set S : Set ((ℂ × ℝ × ℝ) × Nest) := image2
    (fun (p : (ℚ × ℚ) × ℚ × ℚ) (M : Nest) =>
      (((⟨p.1.1, p.1.2⟩ : ℂ), (p.2.1 : ℝ), (p.2.2 : ℝ)), M)) univ listedNests with hS
  have hSc : S.Countable := countable_univ.image2 countable_listedNests _
  have hSn : S.Nonempty := univ_nonempty.image2 ⟨M₀, hM₀⟩
  obtain ⟨L, hL⟩ := hSc.exists_eq_range hSn
  refine ⟨L, fun n r x M hM => ?_⟩
  have h : (((⟨n.1, n.2⟩ : ℂ), (r : ℝ), (x : ℝ)), M) ∈ S :=
    mem_image2_of_mem (a := (n, r, x)) (mem_univ _) hM
  rw [hL] at h
  exact h

/-- The inverse of a collar map on the image of the half plane, with the argument of its
derivative. -/
private theorem slit_collar_inverse {q : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hq : CollarMap q r)
    {L : ℂ → ℝ} (hL : Lift H q L) (hL0 : ∀ t ∈ Ioo (-r) r, Tendsto L (𝓝[H] (t : ℂ)) (𝓝 0)) :
    ∃ F : ℂ → ℂ, (∀ u ∈ H, F (q u) = u) ∧ Lift (q '' H) F (fun w => -L (F w)) ∧
      Tendsto (fun w => -L (F w)) (𝓝[q '' H] 0) (𝓝 0) := by
  have hsub : H ⊆ H ∪ Complex.ofReal '' Ioo (-r) r := subset_union_left
  have hinjH : InjOn q H := hq.inj.mono hsub
  set F := invFunOn q H with hFdef
  have hFq : ∀ u ∈ H, F (q u) = u := fun u hu => hinjH.leftInvOn_invFunOn hu
  have h00 : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.2 hr, hr⟩
  have h0 : (0 : ℂ) ∈ H ∪ Complex.ofReal '' Ioo (-r) r := Or.inr ⟨0, h00, Complex.ofReal_zero⟩
  have hFmaps : MapsTo F (q '' H) H := by
    rintro _ ⟨u, hu, rfl⟩
    rw [hFq u hu]
    exact hu
  -- the inverse is continuous at the images of the half plane and at the tip
  have hcont : ∀ u ∈ H ∪ Complex.ofReal '' Ioo (-r) r, ∀ W ∈ 𝓝 u,
      ∀ᶠ v in 𝓝 (q u), v ∈ H → v ∈ q '' H ∧ F v ∈ W := by
    intro u hu W hW
    filter_upwards [collar_near hq hr le_rfl hu hW] with v hv hvH
    obtain ⟨w, hwW, hw, rfl⟩ := hv (le_of_lt (show 0 < v.im from hvH))
    have hwH : w ∈ H := by
      rcases hw with h | ⟨t, ht, rfl⟩
      · exact h
      · have h1 : 0 < (q t).im := hvH
        rw [(hq.real t ht).1] at h1
        exact absurd h1 (lt_irrefl _)
    exact ⟨mem_image_of_mem _ hwH, by rw [hFq w hwH]; exact hwW⟩
  have hFc : ∀ u ∈ H, ContinuousAt F (q u) := by
    intro u hu W hW
    rw [hFq u hu] at hW
    rw [mem_map]
    filter_upwards [hcont u (hsub hu) W hW, isOpen_halfPlane.mem_nhds (hq.mapsH hu)]
      with v hv hvH using (hv hvH).2
  have hnhds : ∀ u ∈ H, q '' H ∈ 𝓝 (q u) := by
    intro u hu
    filter_upwards [hcont u (hsub hu) univ univ_mem, isOpen_halfPlane.mem_nhds (hq.mapsH hu)]
      with v hv hvH using (hv hvH).1
  have hder : ∀ u ∈ H, HasDerivAt F (deriv q u)⁻¹ (q u) := by
    intro u hu
    have hne : deriv q u ≠ 0 := (hL.2 u hu).1
    have hq1 : HasDerivAt q (deriv q u) (F (q u)) := by
      rw [hFq u hu]
      exact (differentiableAt_of_deriv_ne_zero hne).hasDerivAt
    refine HasDerivAt.of_local_left_inverse (hFc u hu) hq1 hne ?_
    filter_upwards [hnhds u hu] with v hv
    obtain ⟨u', hu', rfl⟩ := hv
    rw [hFq u' hu']
  refine ⟨F, hFq, ⟨?_, ?_⟩, ?_⟩
  · refine (hL.1.comp ?_ hFmaps).neg
    rintro _ ⟨u, hu, rfl⟩
    exact (hFc u hu).continuousWithinAt
  · rintro _ ⟨u, hu, rfl⟩
    have h1 := hL.2 u hu
    show ArgOf (-L (F (q u))) (deriv F (q u))
    rw [(hder u hu).deriv, hFq u hu]
    refine ⟨inv_ne_zero h1.1, ?_⟩
    have h2 : cis (-L u) = (cis (L u))⁻¹ := by
      unfold cis
      rw [← Complex.exp_neg]
      congr 1
      push_cast
      ring
    conv_lhs => rw [h1.2]
    rw [mul_inv, norm_inv, h2, Complex.ofReal_inv]
  · have h1 : Tendsto F (𝓝[q '' H] 0) (𝓝[H] ((0 : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · intro W hW
        rw [mem_map, mem_nhdsWithin_iff_eventually]
        have h := hcont 0 h0 W (by rwa [Complex.ofReal_zero] at hW)
        rw [hq.zero] at h
        filter_upwards [h] with v hv hvS
        obtain ⟨u, hu, rfl⟩ := hvS
        exact (hv (hq.mapsH hu)).2
      · filter_upwards [self_mem_nhdsWithin] with w hw using hFmaps hw
    have h2 := ((hL0 0 h00).comp h1).neg
    rw [neg_zero] at h2
    exact h2

/-- The inward tip is the disk coordinate of the later track. -/
private theorem slit_tip {b : PlaneRay} {s T : ℝ} (hgeo : b.geometricTo T) (hsT : s ≤ T)
    (hrec : reciprocalDisk (b.trace s) s (b.inv s)) (t : ℝ≥0) (ht : s + t ≤ T)
    (hη : b.η (s + t) ∈ b.exterior s) :
    (b.inward s).tip t = b.jCoord s (b.η (s + t)) := by
  have hstep := (hgeo.2.2.2 s hsT).2.2.2 t ht
  have hinv : b.inv s (pt ((b.inward s).tip t)) = pt (b.η (s + t)) := hstep.2.1
  have hcn : ‖(b.inward s).tip t‖ ≤ 1 := by
    obtain ⟨hc, -, hbij, -, -, hU⟩ := hstep.1
    have hcis : cis ((b.inward s).W t) ∈ closure D := by
      have e1 : closure D = closedBall (0 : ℂ) 1 := closure_ball (0 : ℂ) one_ne_zero
      rw [e1, mem_closedBall_zero_iff]
      unfold cis
      rw [Complex.norm_exp_ofReal_mul_I]
    have h1 := hc.image_closure (mem_image_of_mem _ hcis)
    have h2 : radialInv (b.inward s).W t '' D ⊆ D := by
      rw [hbij.image_eq, hU]
      exact (connectedComponentIn_subset _ _).trans sdiff_subset
    have h3 : closure D = closedBall (0 : ℂ) 1 := closure_ball (0 : ℂ) one_ne_zero
    have h4 := closure_mono h2 h1
    rw [h3, mem_closedBall_zero_iff] at h4
    exact h4
  set c := (b.inward s).tip t with hc
  have hc0 : c ≠ 0 := by
    intro h
    rw [h] at hinv
    rw [hrec.2.1] at hinv
    exact (OnePoint.coe_ne_infty _) hinv.symm
  let a : ℕ → ℝ := fun m => 1 - 1 / ((m : ℝ) + 2)
  have ha : ∀ m, 0 < a m ∧ a m < 1 := by
    intro m
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 : 1 / ((m : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    have h2 : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
    exact ⟨sub_pos.2 h1, sub_lt_self _ h2⟩
  have ha1 : Tendsto a atTop (𝓝 1) := by
    have h1 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 2)) atTop (𝓝 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)
      refine h.congr fun m => ?_
      simp only [Function.comp]
      push_cast
      ring
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub h1
    simpa [a] using this
  let c' : ℕ → ℂ := fun m => (a m : ℂ) * c
  have hc' : ∀ m, c' m ∈ (N21_3.puncDisc : Set ℂ) := by
    intro m
    refine ⟨?_, mul_ne_zero (Complex.ofReal_ne_zero.2 (ha m).1.ne') hc0⟩
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (ha m).1]
    exact (mul_le_of_le_one_right (ha m).1.le hcn).trans_lt (ha m).2
  have hc't : Tendsto c' atTop (𝓝 c) := by
    have := ((Complex.continuous_ofReal.tendsto 1).comp ha1).mul_const c
    simpa using this
  have hcl : ∀ z : ℂ, ‖z‖ ≤ 1 → pt z ∈ closure disc := by
    intro z hz1
    have e1 : closure D = closedBall (0 : ℂ) 1 := closure_ball (0 : ℂ) one_ne_zero
    have : z ∈ closure D := by rw [e1, mem_closedBall_zero_iff]; exact hz1
    exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, this, rfl⟩
  have hinvc : Tendsto (fun m => b.inv s (pt (c' m))) atTop (𝓝 (pt (b.η (s + t)))) := by
    have hcont : ContinuousOn (b.inv s) (closure disc) := hrec.1.2
    rw [← hinv]
    have h1 := (hcont (pt c) (hcl c hcn))
    refine h1.tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨(OnePoint.continuous_coe.tendsto c).comp hc't, Eventually.of_forall fun m => ?_⟩)
    exact subset_closure ⟨_, (hc' m).1, rfl⟩
  have hchart : Tendsto (fun m => N21_3.chart (b.inv s) (c' m)) atTop (𝓝 (b.η (s + t))) := by
    rw [(OnePoint.isOpenEmbedding_coe (X := ℂ)).isEmbedding.tendsto_nhds_iff]
    refine hinvc.congr fun m => ?_
    exact N21_3.chart_spec hrec (hc' m)
  have hj : ContinuousAt (b.jCoord s) (b.η (s + t)) := (N21_3.hasDerivAt_jCoord hrec hη).continuousAt
  have h2 : Tendsto c' atTop (𝓝 (b.jCoord s (b.η (s + t)))) :=
    (hj.tendsto.comp hchart).congr fun m => N21_3.jCoord_chart hrec (hc' m)
  exact tendsto_nhds_unique hc't h2

/-- **The restarted segment.** The inward edge of the listed opening, read in the slit chart,
is the slit segment. -/
private theorem slit_restart_segment
    {c : SlitCode} {A : Launch} {a : Passage} {r : ℚ} {u τ σ ρ rr : ℝ}
    (hc : Cut a c r u τ σ) (hA : SlitChartOf c A a u τ) (hρ : 0 < ρ) (hρr : ρ ≤ rr)
    (had : ∀ x : ℝ, |x| ≤ ρ → A.embed (realPt x) ∈ pt '' (a.pos '' Ioc u τ))
    {N : Nest} (hN : N.valid) (hflat : N.outer.flat ⊆ Ioo (-ρ) ρ) {B : Launch} (hB : B.valid N)
    {q : ℂ → ℂ} (hq : CollarMap q rr) (hBq : ∀ w, B.embed (pt w) = pt (q w))
    {o : Opening} (hz : 0 < o.z.im) {M : Nest} (hM : M.valid)
    (hMsub : closure (points M.inner.inside) ⊆ q '' (H ∪ Complex.ofReal '' Ioo (-ρ) ρ))
    (hqK : ∀ w ∈ closure (points N.outer.inside), q w ∈ capRel M.inner)
    (e : Radial)
    (htipc : ContinuousOn e.tip {t : ℝ≥0 | (t : ℝ) < σ - τ})
    (htip : ∀ t : ℝ≥0, 0 < (t : ℝ) → (t : ℝ) < σ - τ →
      o.inv (e.tip t) = q (chartPath A a τ (τ + t)) ∧ e.tip t ≠ o.poleImage) :
    B.segment N (o.toEdge M e) = slitSegment A N (a.piece τ σ) := by
  have hrr : 0 < rr := hρ.trans_le hρr
  have hτσ : τ < σ := hc.τσ
  have huτ : u < τ := hc.uτ
  set w := chartPath A a τ with hw
  have hwτ : w τ = 0 := chartPath_tip
  have hwH : ∀ t ∈ Ioo τ σ, w t ∈ H := fun t ht => (chartPath_of_mem hc hA ht).1
  have hsubF : H ∪ Complex.ofReal '' Ioo (-ρ) ρ ⊆ H ∪ Complex.ofReal '' Ioo (-rr) rr :=
    union_subset_union_right _ (image_mono (Ioo_subset_Ioo (neg_le_neg hρr) hρr))
  have h0flat : (0 : ℂ) ∈ H ∪ Complex.ofReal '' Ioo (-ρ) ρ :=
    Or.inr ⟨0, ⟨neg_lt_zero.2 hρ, hρ⟩, Complex.ofReal_zero⟩
  have hwF : ∀ t ∈ Ico τ σ, w t ∈ H ∪ Complex.ofReal '' Ioo (-ρ) ρ := by
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, hwτ]
      exact h0flat
    · exact Or.inl (hwH t ⟨h, ht.2⟩)
  have hqim : ∀ t ∈ Ico τ σ, 0 ≤ (q (w t)).im := by
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, hwτ, hq.zero, Complex.zero_im]
    · exact le_of_lt (show 0 < (q (w t)).im from hq.mapsH (hwH t ⟨h, ht.2⟩))
  have hqw : ContinuousOn (fun t => q (w t)) (Ico τ σ) := by
    refine hq.diff.continuousOn.comp (continuousOn_chartPath hc hA) fun t ht => ?_
    change w t ∈ H ∪ ball 0 rr
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, hwτ]
      exact Or.inr (mem_ball_self hrr)
    · exact Or.inl (hwH t ⟨h, ht.2⟩)
  -- the curve read by the collar map
  have hmk : ∀ s : ℝ, 0 ≤ s → s < σ - τ →
      ∃ d : RawCurve, ∀ x : unitInterval, d x = pt (q (w (τ + s * x))) := by
    intro s hs0 hs
    have hmem : ∀ x : unitInterval, τ + s * (x : ℝ) ∈ Ico τ σ := by
      intro x
      have h1 : s * (x : ℝ) ≤ s := mul_le_of_le_one_right hs0 x.2.2
      exact ⟨le_add_of_nonneg_right (mul_nonneg hs0 x.2.1), by linarith⟩
    exact ⟨⟨fun x => pt (q (w (τ + s * x))), OnePoint.continuous_coe.comp
      (hqw.comp_continuous (by fun_prop) hmem)⟩, fun _ => rfl⟩
  -- the inward edge is the collar reading of the track
  have hT : 0 < σ - τ := sub_pos.2 hτσ
  have hkey : ∀ s : ℝ, 0 ≤ s → s < σ - τ →
      pt (o.inv (e.tip s.toNNReal)) = pt (q (w (τ + s))) := by
    have hpos : ∀ s : ℝ, 0 < s → s < σ - τ →
        openingBack o (e.tip s.toNNReal) = pt (q (w (τ + s))) ∧ e.tip s.toNNReal ≠ o.poleImage := by
      intro s hs0 hs
      have hcoe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal _ hs0.le
      obtain ⟨h1, h2⟩ := htip s.toNNReal (by rwa [hcoe]) (by rwa [hcoe])
      rw [hcoe] at h1
      exact ⟨by rw [openingBack, if_neg h2, h1], h2⟩
    have hzero : openingBack o (e.tip 0) = pt 0 := by
      set s₀ := (σ - τ) / 2 with hs₀
      have hs₀0 : 0 < s₀ := half_pos hT
      have hs₀1 : s₀ < σ - τ := half_lt_self hT
      have h1 : ContinuousOn (fun s : ℝ => openingBack o (e.tip s.toNNReal)) (Icc 0 s₀) := by
        refine (continuous_openingBack o hz).comp_continuousOn
          (htipc.comp continuous_real_toNNReal.continuousOn fun s hs => ?_)
        change (s.toNNReal : ℝ) < σ - τ
        rw [Real.coe_toNNReal _ hs.1]
        exact hs.2.trans_lt hs₀1
      have h2 : ContinuousOn (fun s : ℝ => pt (q (w (τ + s)))) (Icc 0 s₀) := by
        refine OnePoint.continuous_coe.comp_continuousOn (hqw.comp (by fun_prop) fun s hs => ?_)
        exact ⟨le_add_of_nonneg_right hs.1, by linarith [hs.2]⟩
      have h3 : EqOn (fun s : ℝ => openingBack o (e.tip s.toNNReal))
          (fun s : ℝ => pt (q (w (τ + s)))) (Ioc 0 s₀) := fun s hs =>
        (hpos s hs.1 (hs.2.trans_lt hs₀1)).1
      have h4 := h3.of_subset_closure h1 h2 Ioc_subset_Icc_self
        (by rw [closure_Ioc hs₀0.ne]) (left_mem_Icc.2 hs₀0.le)
      simp only [Real.toNNReal_zero, add_zero] at h4
      rw [h4, hwτ, hq.zero]
    intro s hs0 hs
    have hP : e.tip s.toNNReal ≠ o.poleImage ∧
        openingBack o (e.tip s.toNNReal) = pt (q (w (τ + s))) := by
      rcases hs0.eq_or_lt with h | h
      · rw [← h, Real.toNNReal_zero, add_zero, hwτ, hq.zero]
        refine ⟨fun hp => ?_, hzero⟩
        rw [openingBack, if_pos hp] at hzero
        exact OnePoint.coe_ne_infty _ hzero.symm
      · exact ⟨(hpos s h hs).2, (hpos s h hs).1⟩
    rw [← hP.2, openingBack, if_neg hP.1]
  set S := {t : ℝ≥0 | pt (o.inv (e.tip t)) ∈ M.inner.edge.trace} with hS
  have hC : o.exitClock M e = sInf S := rfl
  -- the edge is reached before the exit
  have hexit : ∃ s : ℝ≥0, (s : ℝ) < σ - τ ∧ s ∈ S := by
    by_contra hcon
    push Not at hcon
    have hin : ∀ t ∈ Ico τ σ, q (w t) ∈ closure (points M.inner.inside) := by
      intro t ht
      set s := t - τ with hs
      have hs0 : 0 ≤ s := sub_nonneg.2 ht.1
      have hs1 : s < σ - τ := by
        rw [hs]
        linarith [ht.2]
      obtain ⟨d, hd⟩ := hmk s hs0 hs1
      have h1 : (Curve.ofRaw d).start = pt 0 := by
        rw [N4_3Rep.start_ofRaw, hd]
        simp [hwτ, hq.zero]
      have hmem : ∀ x : unitInterval, τ + s * (x : ℝ) ∈ Ico τ σ := by
        intro x
        have h1 : s * (x : ℝ) ≤ s := mul_le_of_le_one_right hs0 x.2.2
        exact ⟨le_add_of_nonneg_right (mul_nonneg hs0 x.2.1), by linarith⟩
      have h2 : (Curve.ofRaw d).trace ⊆ closure half := by
        rw [N37_3.trace_ofRaw]
        rintro _ ⟨x, rfl⟩
        rw [hd]
        exact pt_mem_closure_half (hqim _ (hmem x))
      have h3 : (1 : ℝ) ≤ (Curve.ofRaw d).firstTime M.inner.edge.trace := by
        refine le_csInf (insert_nonempty _ _) fun x hx => ?_
        rcases hx with h | ⟨hx01, hE⟩
        · exact h.ge
        exfalso
        have hrun : (Curve.ofRaw d).run x ∈ (Curve.ofRaw d).trace := ⟨x, hx01, rfl⟩
        rw [N37_3.trace_ofRaw] at hrun
        obtain ⟨y, hy⟩ := hrun
        rw [← hy, hd] at hE
        have hsy0 : 0 ≤ s * (y : ℝ) := mul_nonneg hs0 y.2.1
        have hsy : s * (y : ℝ) < σ - τ := (mul_le_of_le_one_right hs0 y.2.2).trans_lt hs1
        rw [← hkey _ hsy0 hsy] at hE
        exact hcon (s * (y : ℝ)).toNNReal (by rwa [Real.coe_toNNReal _ hsy0]) hE
      have h4 := N37_3.run_mem_closure hM.1 h1 h2 zero_le_one h3
      have h5 : (Curve.ofRaw d).run 1 = d 1 := N4_3Rep.finish_ofRaw d
      rw [h5, hd] at h4
      have h6 : τ + s * ((1 : unitInterval) : ℝ) = t := by simp [hs]
      rw [h6] at h4
      exact mem_closure_of_pt h4
    set tn : ℕ → ℝ := fun n => σ - (σ - τ) * (1 / ((n : ℝ) + 2)) with htn
    have htnm : ∀ n, tn n ∈ Ioo τ σ := by
      intro n
      have h1 : 1 / ((n : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have h3 := mul_lt_mul_of_pos_left h1 hT
      have h4 := mul_pos hT h2
      rw [mul_one] at h3
      simp only [htn]
      exact ⟨by linarith, by linarith⟩
    have htnl : Tendsto tn atTop (𝓝 σ) := by
      have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 1)
        refine h.congr fun m => ?_
        simp only [Function.comp]
        push_cast
        ring
      have := (tendsto_const_nhds (x := σ)).sub (h1.const_mul (σ - τ))
      simpa only [mul_zero, sub_zero] using this
    obtain ⟨v, hv, φ, hφ, hlim⟩ := (isCompact_closure_points hM.1).tendsto_subseq
      (fun n => hin _ (Ioo_subset_Ico_self (htnm n)))
    obtain ⟨v0, hv0, rfl⟩ := hMsub hv
    have hwl : Tendsto (fun n => w (tn (φ n))) atTop (𝓝 v0) := by
      intro W hW
      have h := hlim.eventually (collar_near hq hρ hρr hv0 hW)
      rw [mem_map]
      filter_upwards [h] with n hn
      obtain ⟨w', hw'W, hw', heq⟩ := hn (hqim _ (Ioo_subset_Ico_self (htnm _)))
      have : w' = w (tn (φ n)) :=
        hq.inj (hsubF hw') (hsubF (hwF _ (Ioo_subset_Ico_self (htnm _)))) heq
      show w (tn (φ n)) ∈ W
      rw [← this]
      exact hw'W
    have hv0im : 0 ≤ v0.im := by
      rcases hv0 with h | ⟨t, -, rfl⟩
      · exact le_of_lt h
      · exact (Complex.ofReal_im t).ge
    have h1 : Tendsto (fun n => A.embed (pt (w (tn (φ n))))) atTop (𝓝 (A.embed (pt v0))) := by
      refine (hA.cont (pt v0) (pt_mem_closure_half hv0im)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto v0).comp hwl,
          Eventually.of_forall fun n => ?_⟩)
      exact (embed_chartPath hc hA (Ioo_subset_Ico_self (htnm _))).1
    have h2 : Tendsto (fun n => A.embed (pt (w (tn (φ n))))) atTop (𝓝 (pt (a.pos σ))) := by
      have h3 : Tendsto (fun n => a.pos (tn (φ n))) atTop (𝓝 (a.pos σ)) := by
        refine (hc.cont σ (right_mem_Icc.2 (huτ.trans hτσ).le)).tendsto.comp
          (tendsto_nhdsWithin_iff.2 ⟨htnl.comp hφ.tendsto_atTop, Eventually.of_forall fun n => ?_⟩)
        exact ⟨(huτ.trans (htnm _).1).le, (htnm _).2.le⟩
      refine ((OnePoint.continuous_coe.tendsto _).comp h3).congr fun n => ?_
      exact (embed_chartPath hc hA (Ioo_subset_Ico_self (htnm _))).2.symm
    have h4 := tendsto_nhds_unique h1 h2
    rcases hv0 with h | ⟨x, hx, rfl⟩
    · rw [hA.fin _ h] at h4
      have h5 := hA.bij.mapsTo h
      rw [OnePoint.coe_injective h4] at h5
      exact hc.exit ((connectedComponentIn_subset _ _).trans sdiff_subset h5)
    · obtain ⟨z, ⟨t, ht, rfl⟩, hz'⟩ := had x (abs_le.2 ⟨hx.1.le, hx.2.le⟩)
      change A.embed (realPt x) = pt (a.pos σ) at h4
      rw [h4] at hz'
      have h5 := hc.simple ⟨ht.1.le, ht.2.trans hτσ.le⟩
        (right_mem_Icc.2 (huτ.trans hτσ).le) (OnePoint.coe_injective hz')
      linarith [ht.2]
  obtain ⟨s₁, hs₁, hs₁S⟩ := hexit
  set C : ℝ := (o.exitClock M e : ℝ) with hCdef
  have hCs : C < σ - τ := lt_of_le_of_lt (NNReal.coe_le_coe.2 (csInf_le (OrderBot.bddBelow S) hs₁S))
    hs₁
  -- the clock is positive
  have h0N : (0 : ℂ) ∈ closure (points N.outer.inside) := by
    refine mem_closure_of_pt ?_
    exact N4_1.realPt_mem_closure hN.2.2.1 ⟨hN.2.2.1.1.le, hN.2.2.1.2.1.le⟩
  have hC0 : 0 < C := by
    have h0M : (0 : ℂ) ∈ capRel M.inner := hq.zero ▸ hqK 0 h0N
    obtain ⟨ε, hε, hsub⟩ := capRel_relOpen hM.1 h0M
    have h1 : Tendsto (fun t => q (w t)) (𝓝[Ico τ σ] τ) (𝓝 0) := by
      have h := (hqw τ (left_mem_Ico.2 hτσ)).tendsto
      rwa [hwτ, hq.zero] at h
    obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhdsWithin_iff.1 (h1 (ball_mem_nhds 0 hε))
    have h2 : min δ (σ - τ) ≤ C := by
      have h3 : (min δ (σ - τ)).toNNReal ≤ sInf S := by
        refine le_csInf ⟨s₁, hs₁S⟩ fun t ht => ?_
        by_contra hlt
        have h4 : (t : ℝ) < min δ (σ - τ) := by
          have := NNReal.coe_lt_coe.2 (not_le.1 hlt)
          rwa [Real.coe_toNNReal _ (le_min hδ.le hT.le)] at this
        have h5 : τ + (t : ℝ) ∈ Ico τ σ :=
          ⟨le_add_of_nonneg_right t.2, by linarith [min_le_right δ (σ - τ)]⟩
        have h6 : q (w (τ + t)) ∈ ball (0 : ℂ) ε := by
          refine hδs ⟨?_, h5⟩
          rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg t.coe_nonneg]
          exact h4.trans_le (min_le_left _ _)
        have h7 := hsub ⟨h6, hqim _ h5⟩
        have h8 := hkey t t.2 (h4.trans_le (min_le_right _ _))
        rw [Real.toNNReal_coe] at h8
        change pt (o.inv (e.tip t)) ∈ M.inner.edge.trace at ht
        rw [h8] at ht
        exact capRel_notMem_edge hM.1 h7 ht
      have := NNReal.coe_le_coe.2 h3
      rwa [Real.coe_toNNReal _ (le_min hδ.le hT.le)] at this
    exact lt_of_lt_of_le (lt_min hδ hT) h2
  obtain ⟨d, hd⟩ := hmk C hC0.le hCs
  have hdmem : ∀ x : unitInterval, τ + C * (x : ℝ) ∈ Ico τ σ := by
    intro x
    have h1 : C * (x : ℝ) ≤ C := mul_le_of_le_one_right hC0.le x.2.2
    exact ⟨le_add_of_nonneg_right (mul_nonneg hC0.le x.2.1), by linarith⟩
  have hdi : Function.Injective d := by
    intro x y h
    rw [hd, hd] at h
    have h1 := hq.inj (hsubF (hwF _ (hdmem x))) (hsubF (hwF _ (hdmem y)))
      (OnePoint.coe_injective h)
    have h2 := (embed_chartPath hc hA (hdmem x)).2
    have h3 := (embed_chartPath hc hA (hdmem y)).2
    rw [← hw, h1] at h2
    have h4 := OnePoint.coe_injective (h2.symm.trans h3)
    have h5 := hc.simple ⟨(huτ.le.trans (hdmem x).1), (hdmem x).2.le⟩
      ⟨(huτ.le.trans (hdmem y).1), (hdmem y).2.le⟩ h4
    exact Subtype.ext (mul_left_cancel₀ hC0.ne' (add_left_cancel h5))
  have hedge : o.toEdge M e = Curve.ofRaw d := by
    refine N1_2.ofFun_eq_ofRaw fun x => ?_
    have h1 : C * (x : ℝ) ≤ C := mul_le_of_le_one_right hC0.le x.2.2
    rw [hd]
    exact (hkey _ (mul_nonneg hC0.le x.2.1) (h1.trans_lt hCs)).symm
  rw [hedge]
  refine segment_read hc hA hρ had hN hflat hB (C := C) (fun T hT' hin => ?_) d
    (fun x => by rw [hd, hBq]) hdi
  by_contra hlt
  have h1 : sInf S < (T - τ).toNNReal := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (sub_nonneg.2 hT'.1.le)]
    exact not_le.1 hlt
  obtain ⟨t, ht, htT⟩ := exists_lt_of_csInf_lt ⟨s₁, hs₁S⟩ h1
  have htT' : (t : ℝ) < T - τ := by
    have := NNReal.coe_lt_coe.2 htT
    rwa [Real.coe_toNNReal _ (sub_nonneg.2 hT'.1.le)] at this
  have h2 := hin (τ + t) ⟨le_add_of_nonneg_right t.2, by linarith⟩
  have h3 := mem_closure_of_pt (N4_1.closure_inner_subset hN h2)
  have h4 := hkey t t.2 (by linarith [hT'.2])
  rw [Real.toNNReal_coe] at h4
  change pt (o.inv (e.tip t)) ∈ M.inner.edge.trace at ht
  rw [h4] at ht
  exact capRel_notMem_edge hM.1 (hqK _ h3) ht

/-- **The slit transition.** -/
theorem slitTransition (hk : flowing k) : SlitTransition k := by
  obtain ⟨Ls, hLs⟩ := slit_listing
  refine ⟨Ls, fun {Ω} _ d P z θ h γ hF c hc => ?_⟩
  haveI : IsProbabilityMeasure P := hF.2.2.1
  filter_upwards [ae_regular_rays hF, arm_rays d P z θ h γ hF, slit_admissible d P z θ h γ hF]
    with x hreg hrays hadm
  intro i r u τ σ n Φ α a hcut htime hA hflank
  have hcd : closure c.out.disk ⊆ points d.U := hc.1
  set Q : Set ℂ := (fun v => v - z i) '' closure c.out.disk with hQdef
  have hQc : IsCompact Q :=
    (show IsCompact (closure c.out.disk) from isBounded_ball.isCompact_closure).image
      (continuous_id.sub continuous_const)
  have hQU : Q ⊆ points (around d.U (z i)) := by
    rintro v ⟨y, hy, rfl⟩
    by_cases htop : d.U = ⊤
    · have : around d.U (z i) = ⊤ := by simp [around, htop]
      rw [this]
      trivial
    · rw [points_around htop]
      change y - z i + z i ∈ points d.U
      rw [sub_add_cancel]
      exact hcd hy
  have hσ : Ray.live (around d.U (z i)) (γ x i) σ := hcut.mem
  obtain ⟨m, hnm, hτm, hσm, hQm, hη, hUa, hXa⟩ :=
    arm_stage d.U (z i) (γ x i) (hreg i) τ σ n htime.le hσ hQc hQU
  refine ⟨m, hτm, hσm, ?_⟩
  obtain ⟨g, j, ρf, hfl, hgα⟩ := hflank
  have hflank_e := arm_flank_congr hη.symm hUa.symm hXa.symm hfl
  set e := γ x i m with he
  set f : ℂ → ℂ := fun w => localCoord Φ w - z i with hfdef
  have hfl' := hflank_e
  obtain ⟨hρ0, hρ4, hfd, hfi, hfm, hflim, o₀, ho₀, hv₀, hu₀, hrec, hjlim, -⟩ := hfl'
  have hX0 : e.X τ ∈ Ioo 0 fullTurn :=
    slit_gap (hreg i) hcut (hc.2 i) hτm.le (hadm i m) (fun s hs => (hrays i m).2 s hs)
  obtain ⟨nn, r₀, x₀, hov, hou⟩ := arm_opening o₀ hv₀ hu₀
  obtain ⟨o, hodef⟩ : ∃ o : Opening, o = ⟨e.lifted (Seed.flow k 0 0).ρ τ,
      ⟨nn.1, nn.2⟩, (r₀ : ℝ), (x₀ : ℝ)⟩ := ⟨_, rfl⟩
  have hoa : o.a = e.lifted (Seed.flow k 0 0).ρ τ := by rw [hodef]
  have hoo : o = ⟨o₀.a, ⟨nn.1, nn.2⟩, (r₀ : ℝ), (x₀ : ℝ)⟩ := by rw [hodef, ho₀]
  have hov' : o.valid := by rw [hoo]; exact hov
  have hou' : o.unforced := by rw [hoo]; exact hou
  have hz : 0 < o.z.im := by
    have h1 := hov'.2.1
    have h2 := hov'.2.2.1
    linarith
  have hevlim : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∃ p ∈ e.trace τ,
      Tendsto f (𝓝[H] (t : ℂ)) (𝓝 p) := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hρ0) hρ0] with t ht using hflim t ht
  obtain ⟨rr, hrr, q, hqd, hqf, hq0, hqH, hqi, hqm, hqre⟩ :=
    reflectJoint e τ f o hrec hfd hfi hfm hevlim (by rw [hoa, ← ho₀]; exact hjlim) hz
  have hq : CollarMap q rr := ⟨hqd, hq0, hqH, hqi, hqm, hqre⟩
  have hqf' : ∀ u ∈ H, q u = o.inv (e.jCoord τ (f u)) := fun u hu => hqf hu
  have hloc0 : ∀ jj, o.location jj ≠ 0 := by
    intro jj
    have hg := IGBlueprint.Lib.N27_1.OpeningWord.gap_lifted' o hoa jj
    have hgm : o.a.gap jj ∈ Ioo 0 (2 * π) := by
      rw [hg]
      unfold fullTurn at hX0 ⊢
      exact ⟨by linarith [hX0.2], by linarith [hX0.1]⟩
    refine IGBlueprint.Lib.N27_1.OpeningWord.location_ne_zero o hz jj hgm fun hpv => ?_
    apply hov'.2.2.2.1 jj
    rw [← arm_cis_pivot o hz, ← hpv]
    unfold CircleWord.gap CircleWord.offset cis
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-(o.a.turns jj), ?_⟩
    push_cast
    ring
  obtain ⟨ρa, hρa, had⟩ := adapted_small hcut hA
  -- the collar readings near zero avoid the marks of the opening
  obtain ⟨ρm, hρm, hmk⟩ : ∃ ρm > 0, ∀ t : ℝ, |t| < ρm → (q t).re ∉ range o.location := by
    have hc0 : ContinuousAt (fun t : ℝ => (q t).re) 0 := by
      have h1 : ContinuousAt q ((0 : ℝ) : ℂ) := by
        rw [Complex.ofReal_zero]
        exact hq.diff.continuousOn.continuousAt
          ((isOpen_halfPlane.union isOpen_ball).mem_nhds (Or.inr (mem_ball_self hrr)))
      exact Complex.continuous_re.continuousAt.comp (h1.comp Complex.continuous_ofReal.continuousAt)
    have h2 : (q (0 : ℝ)).re ∈ (range o.location)ᶜ := by
      rw [Complex.ofReal_zero, hq0, Complex.zero_re]
      rintro ⟨jj, hjj⟩
      exact hloc0 jj hjj
    obtain ⟨ρm, hρm, hs⟩ := Metric.mem_nhds_iff.1
      (hc0.preimage_mem_nhds ((finite_range o.location).isClosed.isOpen_compl.mem_nhds h2))
    exact ⟨ρm, hρm, fun t ht => hs (by rwa [mem_ball_zero_iff, Real.norm_eq_abs])⟩
  obtain ⟨ρ₁, hρ1pos, hρ1f, hρ1r, hρ1a, hρ1m⟩ :
      ∃ ρ₁ > 0, ρ₁ ≤ ρf ∧ ρ₁ ≤ rr ∧ ρ₁ ≤ ρa ∧ ρ₁ ≤ ρm :=
    ⟨min (min ρf rr) (min ρa ρm), lt_min (lt_min hρ0 hrr) (lt_min hρa hρm),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨ρ₁, hρ1pos, fun N hN hflat => ?_⟩
  have hzq : o.z ∉ q '' H := by
    rintro ⟨u, hu, hzu⟩
    have h1 := arm_transition _ _ hrec _ hfm o hz hqf' hu
    rw [hzu] at h1
    have h2 : o.f o.z = 0 := by simp [Opening.f]
    rw [h2] at h1
    exact (N21_3.jCoord_mem (e := e) (s := τ) hrec (hfm hu)).2 h1.symm
  -- the listed nest around the image of the given one
  set K := closure (points N.outer.inside) with hKdef
  have hKc : IsCompact K := isCompact_closure_points hN.2.2.1
  have hNf : -ρ₁ < N.outer.l ∧ N.outer.r < ρ₁ := by
    have hlr : N.outer.l ≤ N.outer.r := (hN.2.2.1.1.trans hN.2.2.1.2.1).le
    exact ⟨(hflat (left_mem_Icc.2 hlr)).1, (hflat (right_mem_Icc.2 hlr)).2⟩
  obtain ⟨δ₀, hδ₀, hδρ, hδl, hδr⟩ : ∃ δ₀ > 0, δ₀ < ρ₁ ∧ -δ₀ < N.outer.l ∧ N.outer.r < δ₀ := by
    have h1 : max (-N.outer.l) N.outer.r < ρ₁ := max_lt (by linarith [hNf.1]) hNf.2
    have h2 : 0 < max (-N.outer.l) N.outer.r :=
      lt_of_lt_of_le hN.2.2.1.2.1 (le_max_right _ _)
    obtain ⟨δ₀, h3, h4⟩ := exists_between h1
    exact ⟨δ₀, h2.trans h3, h4, by linarith [le_max_left (-N.outer.l) N.outer.r],
      lt_of_le_of_lt (le_max_right _ _) h3⟩
  have hKH : ∀ w ∈ K, w ∈ H ∨ w ∈ Complex.ofReal '' Ioo (-δ₀) δ₀ := by
    intro w hw
    rcases closure_points_subset hN.2.2.1 hw with h | ⟨t, ht, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨t, ⟨hδl.trans_le ht.1, ht.2.trans_lt hδr⟩, rfl⟩
  obtain ⟨M, hMm, hKM, hMsub, hwM, hME⟩ := slit_nest hq hδ₀ hδρ hρ1r hKc hKH
    (E := range o.location) (fun t ht => hmk t (lt_of_lt_of_le (abs_lt.2 ⟨ht.1, ht.2⟩) hρ1m))
    (w₀ := o.z) hz hzq
  have hM : M.valid := valid_of_listed hMm
  have husable : o.usable M := ⟨hov', hM, hwM⟩
  obtain ⟨idx, hidx⟩ := hLs nn r₀ x₀ M hMm
  have h1 : (Ls idx).1 = ((⟨nn.1, nn.2⟩ : ℂ), (r₀ : ℝ), (x₀ : ℝ)) := by rw [hidx]
  have h2 : (Ls idx).2 = M := by rw [hidx]
  -- the collar map as a launch
  obtain ⟨L, hL, hL0⟩ := exists_collarLift hrr hq
  obtain ⟨E, hE⟩ : ∃ E : SphereMap, ∀ y, E y = y.elim pole (fun v => pt (q v)) :=
    ⟨_, fun _ => rfl⟩
  have hEpt : ∀ v, E (pt v) = pt (q v) := fun v => hE _
  have hloc : localCoord E = q := funext fun v => by
    show value (E (pt v)) = q v
    rw [hEpt]
    rfl
  have hρs : -2 < (Seed.flow k 0 0).ρ := by
    simp only [Seed.flow, mul_zero, zero_div, add_zero]
    linarith [hk.2]
  have hready : o.word.ready :=
    IGBlueprint.Lib.N27_1.OpeningWord.word_ready_lifted o hov' hz hρs hoa
  have hflatF : ∀ t ∈ N.outer.flat, t ∈ Ioo (-rr) rr := fun t ht =>
    ⟨lt_of_le_of_lt (neg_le_neg hρ1r) (hflat ht).1, (hflat ht).2.trans_le hρ1r⟩
  have hUK : closure (points N.outer.inside) ⊆ H ∪ Complex.ofReal '' Ioo (-rr) rr := by
    intro w hw
    rcases closure_points_subset hN.2.2.1 hw with h | ⟨t, ht, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨t, hflatF t ht, rfl⟩
  have hUH : points N.outer.inside ⊆ H := points_subset_H hN.2.2.1
  have hpt : Topology.IsOpenEmbedding pt := OnePoint.isOpenEmbedding_coe
  have hON : onSphere N.outer.inside = pt '' points N.outer.inside := rfl
  have hpole : pole ∉ closure (pt '' points N.outer.inside) := by
    rw [← hON]
    exact hN.2.2.1.2.2.2.2.2.2.2
  have hclos : closure (pt '' points N.outer.inside) = pt '' K := by
    refine Subset.antisymm (fun p hp => ?_) (image_closure_subset_closure_image hpt.continuous)
    induction p using OnePoint.rec with
    | infty => exact absurd hp hpole
    | coe w => exact ⟨w, mem_closure_of_pt hp, rfl⟩
  have hreal : ∀ t ∈ N.outer.flat, (t : ℂ) ∈ K := by
    intro t ht
    exact mem_closure_of_pt (N4_1.realPt_mem_closure hN.2.2.1 ht)
  have hwall : ∀ t ∈ N.outer.flat, (value (E (realPt t))).re = (q t).re := by
    intro t _
    show (value (E (pt (t : ℂ)))).re = _
    rw [hEpt]
    rfl
  have hBv : Launch.valid N ⟨o.word, E, L⟩ := by
    unfold Launch.valid
    dsimp only
    rw [hON, hclos]
    refine ⟨hready, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hEpt, hq0]
    · rintro _ ⟨w, hw, rfl⟩
      have h : ContinuousWithinAt q K w := by
        refine (hq.diff.continuousOn.continuousAt
          ((isOpen_halfPlane.union isOpen_ball).mem_nhds ?_)).continuousWithinAt
        rcases hUK hw with h | ⟨t, ht, rfl⟩
        · exact Or.inl h
        · exact Or.inr (ofReal_mem_ball ht)
      unfold ContinuousWithinAt
      rw [← hpt.isEmbedding.map_nhdsWithin_eq, tendsto_map'_iff,
        show E ∘ pt = pt ∘ q from funext hEpt, hEpt]
      exact (hpt.continuous.tendsto _).comp h
    · rintro _ ⟨a1, ha1, rfl⟩ _ ⟨a2, ha2, rfl⟩ h
      rw [hEpt, hEpt] at h
      rw [hqi (hUK ha1) (hUK ha2) (hpt.injective h)]
    · rintro _ ⟨w, hw, rfl⟩
      rw [hEpt]
      exact mem_image_of_mem _ (hqH (hUH hw))
    · rintro ⟨_, ⟨w, hw, rfl⟩, h⟩
      rw [hEpt] at h
      exact OnePoint.coe_ne_infty _ h
    · show DifferentiableOn ℂ (localCoord E) (points N.outer.inside)
      rw [hloc]
      exact hqd.mono (hUH.trans subset_union_left)
    · show Lift (points N.outer.inside) (localCoord E) L
      rw [hloc]
      exact ⟨hL.1.mono hUH, fun w hw => hL.2 w (hUH hw)⟩
    · intro t ht t' ht' h
      show (value (E (realPt t))).re < (value (E (realPt t'))).re
      rw [hwall t ht, hwall t' ht']
      exact hqm (hflatF t ht) (hflatF t' ht') h
    · intro t ht
      show E (realPt t) = realPt (value (E (realPt t))).re
      rw [hwall t ht]
      show E (pt (t : ℂ)) = pt (((q t).re : ℝ) : ℂ)
      rw [hEpt]
      congr 1
      exact Complex.ext rfl (by rw [(hqre t (hflatF t ht)).1, Complex.ofReal_im])
  have hmatchM : baseLaunch.matchesOn M k o.model :=
    arm_matches k hM o hready.1 (fun jj h => hME _ h ⟨jj, rfl⟩)
  have hmatch : baseLaunch.matchesOn N k ⟨o.word, E, L⟩ := by
    intro t ht
    have htf : t ∈ N.outer.flat := Ioo_subset_Icc_self ht
    have htr : t ∈ Ioo (-rr) rr := hflatF t htf
    have h00 : (0 : ℝ) ∈ Ioo (-rr) rr := ⟨neg_lt_zero.2 hrr, hrr⟩
    have hq00 : (q (0 : ℝ)).re = 0 := by rw [Complex.ofReal_zero, hq0, Complex.zero_re]
    set y := (q t).re with hy
    have hqt : q t = (y : ℂ) := Complex.ext rfl (by rw [(hqre t htr).1, Complex.ofReal_im])
    have hneg : t < 0 → y < 0 := fun h => by
      have h1 := hqm htr h00 h
      simp only [hq00] at h1
      exact h1
    have hpos : 0 < t → 0 < y := fun h => by
      have h1 := hqm h00 htr h
      simp only [hq00] at h1
      exact h1
    have hzero : t = 0 → y = 0 := fun h => by rw [hy, h, hq00]
    have hyt : y = 0 ↔ t = 0 := by
      refine ⟨fun h => ?_, hzero⟩
      rcases lt_trichotomy t 0 with h1 | h1 | h1
      · exact absurd h (hneg h1).ne
      · exact h1
      · exact absurd h (hpos h1).ne'
    have hyM : y ∈ Ioo M.outer.l M.outer.r := by
      have h1 := hKM (mem_image_of_mem q (hreal t htf))
      rw [hqt] at h1
      rcases h1 with h1 | ⟨s, hs, hsy⟩
      · have : 0 < ((y : ℝ) : ℂ).im := points_subset_H hM.1 h1
        rw [Complex.ofReal_im] at this
        exact absurd this (lt_irrefl _)
      · have hsy' : s = y := Complex.ofReal_injective hsy
        rw [hsy'] at hs
        have w1 := hM.2.2.2.1
        have w2 := hM.2.2.2.2
        exact ⟨(w2.1.trans w1.1).trans hs.1, hs.2.trans (w1.2.1.trans w2.2.1)⟩
    have hwb : baseLaunch.wall t = t := rfl
    have hwB : Launch.wall ⟨o.word, E, L⟩ t = y := hwall t htf
    obtain ⟨hm1, -, -⟩ := hmatchM y hyM
    have hwy : baseLaunch.wall y = y := rfl
    have hwm : o.model.wall y = y := rfl
    rw [hwy, hwm] at hm1
    change (y ∈ Word.bare.marks ↔ y ∈ o.word.marks) at hm1
    rw [hwb, hwB]
    have hmk0 : t ∈ Word.bare.marks ↔ y ∈ o.word.marks := by
      rw [← hm1, slit_bare_marks, mem_singleton_iff, mem_singleton_iff, hyt]
    refine ⟨hmk0, ⟨0, tendsto_const_nhds, ?_⟩, fun htm => ?_⟩
    · exact (hL0 t htr).mono_left (nhdsWithin_mono _ hUH)
    · change t ∉ Word.bare.marks at htm
      have ht0 : t ≠ 0 := by
        rwa [slit_bare_marks, mem_singleton_iff] at htm
      have hy0 : y ∉ Word.bare.marks := by
        rw [slit_bare_marks, mem_singleton_iff, hyt]
        exact ht0
      obtain ⟨-, -, hm3⟩ := hmatchM y hyM
      rw [hwy, hwm] at hm3
      have h3 : Word.bare.heights k y = o.word.heights k y := hm3 hy0
      show Word.bare.heights k t = o.word.heights k y
      rw [← h3, slit_bare_heights, slit_bare_heights]
      rcases ht0.lt_or_gt with h | h
      · rw [if_pos (hneg h), if_pos h]
      · rw [if_neg (hpos h).not_gt, if_neg h.not_gt]
  -- the window of the listed nest
  have hfS : ∀ w ∈ H, f w ∈ (fun v => v - z i) '' c.dom (a.pos '' Icc u τ) :=
    fun w hw => mem_image_of_mem _ (hA.bij.mapsTo hw)
  have hdom : c.dom (a.pos '' Icc u τ) ⊆ c.out.disk :=
    (connectedComponentIn_subset _ _).trans sdiff_subset
  have hSQ : closure ((fun v => v - z i) '' c.dom (a.pos '' Icc u τ)) ⊆ Q :=
    closure_minimal (image_mono (hdom.trans subset_closure)) hQc.isClosed
  have hlimρ : ∀ t ∈ Ioo (-ρ₁) ρ₁, ∃ p, Tendsto f (𝓝[H] (t : ℂ)) (𝓝 p) := by
    intro t ht
    obtain ⟨p, -, hp⟩ := hflim t ⟨lt_of_le_of_lt (neg_le_neg hρ1f) ht.1, ht.2.trans_le hρ1f⟩
    exact ⟨p, hp⟩
  have hwin : MapsTo (localCoord (e.inv τ) ∘ o.f) (closure (points M.outer.inside))
      (points (exhauster (around d.U (z i)) m)) := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := hMsub hw
    exact hQm (hSQ (arm_image e τ hrec f hfm o hz hq hρ1r hqf' hlimρ hfS v hv))
  -- the given nest lands in the inner cap
  have hMinner : closure (points M.inner.inside) ⊆ closure (points M.outer.inside) := by
    intro w hw
    refine mem_closure_of_pt (N4_1.closure_inner_subset hM ?_)
    exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨w, hw, rfl⟩
  have hrel : capRel M.inner ⊆ closure (points M.inner.inside) := by
    rintro w (hw | ⟨t, ht, rfl⟩)
    · exact subset_closure hw
    · exact mem_closure_of_pt (N4_1.realPt_mem_closure hM.1 (Ioo_subset_Icc_self ht))
  have hqK : ∀ w ∈ closure (points N.outer.inside), q w ∈ capRel M.inner :=
    fun w hw => hKM (mem_image_of_mem q hw)
  have hmaps : MapsTo (localCoord E) (closure (points N.outer.inside))
      (closure (points M.inner.inside)) := by
    rw [hloc]
    exact fun w hw => hrel (hqK w hw)
  have hphi : ∀ w ∈ onSphere N.outer.inside,
      E w = pt (o.inv (e.jCoord τ (value (Φ w) - z i))) := by
    rintro _ ⟨v, hv, rfl⟩
    rw [hEpt, hqf' v (hUH hv)]
    rfl
  -- containments of the nest caps
  have hNmo : points N.middle.inside ⊆ points N.outer.inside :=
    points_of_onSphere hN.2.2.2.2.2.2.1
  have hMim : points M.inner.inside ⊆ points M.middle.inside :=
    points_of_onSphere hM.2.2.2.1.2.2.1
  have hMmo : points M.middle.inside ⊆ points M.outer.inside :=
    points_of_onSphere hM.2.2.2.2.2.2.1
  have hNmH : points N.middle.inside ⊆ H := hNmo.trans hUH
  have hMH : points M.outer.inside ⊆ H := points_subset_H hM.2.2.1
  have hMmq : points M.middle.inside ⊆ q '' H := by
    intro w hw
    have hwH : w ∈ H := hMH (hMmo hw)
    obtain ⟨v, hv, rfl⟩ := hMsub (subset_closure (hMmo hw))
    rcases hv with hv | ⟨t, ht, rfl⟩
    · exact mem_image_of_mem _ hv
    · have h1 : 0 < (q t).im := hwH
      rw [(hqre t ⟨lt_of_le_of_lt (neg_le_neg hρ1r) ht.1, ht.2.trans_le hρ1r⟩).1] at h1
      exact absurd h1 (lt_irrefl _)
  -- the field
  obtain ⟨F, hFq, hFA, hFA0⟩ := slit_collar_inverse hrr hq hL hL0
  set V₀ : Window := ⟨c.out.disk, isOpen_ball⟩ with hV₀
  have hV₀U : V₀ ≤ d.U := fun w hw => hcd (subset_closure hw)
  have hfV : ∀ u ∈ H, f u + z i ∈ points V₀ := by
    intro u hu
    show localCoord Φ u - z i + z i ∈ c.out.disk
    rw [sub_add_cancel]
    exact hdom (hA.bij.mapsTo hu)
  have hNq : closure (points M.outer.inside) ⊆ q '' (H ∪ Complex.ofReal '' Ioo (-rr) rr) :=
    hMsub.trans (image_mono (union_subset_union_right _
      (image_mono (Ioo_subset_Ioo (neg_le_neg hρ1r) hρ1r))))
  have hfield : ∀ fld : Fld d.U,
      coordField N.middle.inside (localCoord E) L (chi k)
        (o.fromExit M (Seed.flow k 0 0) τ
          (e, moveField (around d.U (z i)) (z i) (θ i * (Seed.flow k 0 0).σ) fld)).2
      = coordField N.middle.inside (localCoord Φ) α (chi k) fld := by
    intro fld
    rw [arm_identity hk d (z i) (θ i) fld V₀ hV₀U e τ f g j ρf hflank_e hfV o hoa husable hq hqf'
      hNq hFq hFA hFA0]
    obtain ⟨b, hb⟩ := hA.lift
    have hαc : ContinuousOn α H := by
      have h1 : ContinuousOn (fun w => α w + b) H := hb.1
      exact (h1.sub (continuousOn_const (c := b))).congr fun w _ => (add_sub_cancel_right _ _).symm
    have hFmaps : MapsTo F (q '' H) H := by
      rintro _ ⟨u, hu, rfl⟩
      rw [hFq u hu]
      exact hu
    have hFd : DifferentiableOn ℂ F (q '' H) := fun w hw =>
      (differentiableAt_of_deriv_ne_zero (hFA.2 w hw).1).differentiableWithinAt
    have hFi : InjOn F (q '' H) := by
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ h
      rw [hFq u hu, hFq v hv] at h
      rw [h]
    have hmFq : MapsTo F (points M.middle.inside) H := hFmaps.mono_left hMmq
    set a₁ : ℂ → ℝ := fun w =>
      θ i * chi k - chi k * (g (F w) + -L (F w) + (j : ℝ) * fullTurn) with ha₁
    have ha₁c : ContinuousOn a₁ (points M.middle.inside) := by
      have h1 : ContinuousOn (fun w => θ i * chi k - chi k * (α (F w) + θ i - L (F w)))
          (points M.middle.inside) := by
        have hFc := (hFd.continuousOn.mono hMmq)
        exact continuousOn_const.sub (continuousOn_const.mul
          (((hαc.comp hFc hmFq).add continuousOn_const).sub (hL.1.comp hFc hmFq)))
      refine h1.congr fun w hw => ?_
      have h2 := hgα _ (hmFq hw)
      simp only [ha₁]
      rw [← h2]
      ring
    set f₁ : ℂ → ℂ := fun w => f (F w) + z i with hf₁
    have hf₁d : DifferentiableOn ℂ f₁ (points M.middle.inside) :=
      (hfd.comp (hFd.mono hMmq) hmFq).add_const (z i)
    have hf₁i : InjOn f₁ (points M.middle.inside) := by
      intro w hw w' hw' h
      have h1 : f (F w) = f (F w') := add_right_cancel h
      exact hFi (hMmq hw) (hMmq hw') (hfi (hmFq hw) (hmFq hw') h1)
    have hf₁m : MapsTo f₁ (points M.middle.inside) (points V₀) :=
      fun w hw => hfV _ (hmFq hw)
    have hqd' : DifferentiableOn ℂ q (points N.middle.inside) :=
      hqd.mono (hNmH.trans subset_union_left)
    have hqi' : InjOn q (points N.middle.inside) :=
      hqi.mono (hNmH.trans subset_union_left)
    have hqm' : MapsTo q (points N.middle.inside) (points M.middle.inside) := by
      intro w hw
      have h1 := hqK w (subset_closure (hNmo hw))
      rcases h1 with h1 | ⟨t, -, ht⟩
      · exact hMim h1
      · have h2 : 0 < (q w).im := hqH (hNmH hw)
        rw [← ht, Complex.ofReal_im] at h2
        exact absurd h2 (lt_irrefl _)
    have hLc : ContinuousOn (fun u => -chi k * L u) (points N.middle.inside) :=
      continuousOn_const.mul (hL.1.mono hNmH)
    show pullAdd N.middle.inside (localCoord E) (fun u => -chi k * L u)
        (pullAdd M.middle.inside f₁ a₁ (restrictField V₀ fld))
      = pullAdd N.middle.inside (localCoord Φ) (fun u => -chi k * α u) fld
    rw [hloc, N4_6FieldCompose.pullAdd_comp hf₁d hf₁i hf₁m ha₁c hqd' hqi' hqm' hLc]
    have hcomp : EqOn (f₁ ∘ q) (localCoord Φ) (points N.middle.inside) := by
      intro w hw
      show f (F (q w)) + z i = localCoord Φ w
      rw [hFq w (hNmH hw)]
      exact sub_add_cancel _ _
    have hcal : EqOn (fun u => a₁ (q u) + -chi k * L u) (fun u => -chi k * α u)
        (points N.middle.inside) := by
      intro w hw
      have h2 := hgα w (hNmH hw)
      show θ i * chi k - chi k * (g (F (q w)) + -L (F (q w)) + (j : ℝ) * fullTurn)
          + -chi k * L w = -chi k * α w
      rw [hFq w (hNmH hw)]
      linear_combination (-chi k) * h2
    rw [N29_1.pullAdd_eqOn (fun w hw => hcomp hw) (fun w hw => hcal hw)]
    have hΦd : DifferentiableOn ℂ (localCoord Φ) (points N.middle.inside) := hA.holo.mono hNmH
    have hΦi : InjOn (localCoord Φ) (points N.middle.inside) := hA.bij.injOn.mono hNmH
    have hΦm : MapsTo (localCoord Φ) (points N.middle.inside) (points V₀) :=
      fun w hw => hdom (hA.bij.mapsTo (hNmH hw))
    have hΦa : ContinuousOn (fun u => -chi k * α u) (points N.middle.inside) :=
      continuousOn_const.mul (hαc.mono hNmH)
    exact IGBlueprint.Lib.N27_1.pullAdd_restrict_input hV₀U hΦd hΦi hΦm hΦa fld
  -- the slit segment
  have hgeo := (hrays i m).1
  have hsegment : ∀ fld : Fld d.U,
      (⟨o.word, E, L⟩ : Launch).segment N (o.fromExit M (Seed.flow k 0 0) τ
        (e, moveField (around d.U (z i)) (z i) (θ i * (Seed.flow k 0 0).σ) fld)).1
      = slitSegment ⟨Word.bare, Φ, α⟩ N (a.piece τ σ) := by
    intro fld
    show (⟨o.word, E, L⟩ : Launch).segment N (o.toEdge M (e.inward τ)) = _
    have hsT : τ ≤ Ray.endTime (around d.U (z i)) (γ x i) m := hτm.le
    refine slit_restart_segment (A := ⟨Word.bare, Φ, α⟩) hcut hA hρ1pos hρ1r
      (fun t ht => had t (ht.trans hρ1a)) hN hflat hBv hq hEpt hz hM
      (hMinner.trans hMsub) hqK (e.inward τ) ?_ ?_
    · refine ((hgeo.2.2.2 τ hsT).2.2.1).mono fun t ht => ?_
      change τ + (t : ℝ) ≤ Ray.endTime (around d.U (z i)) (γ x i) m
      have h1 : (t : ℝ) < σ - τ := ht
      linarith
    · intro t ht0 ht
      have ht0' : τ < τ + (t : ℝ) := lt_add_of_pos_right _ ht0
      have htσ : τ + (t : ℝ) < σ := by linarith
      have htm : τ + (t : ℝ) ≤ Ray.endTime (around d.U (z i)) (γ x i) m := htσ.le.trans hσm
      obtain ⟨hwH, hwp⟩ := chartPath_of_mem hcut hA ⟨ht0', htσ⟩
      have hI : τ + (t : ℝ) ∈ a.I := ⟨m, htm⟩
      have hpos : a.pos (τ + t) = e.η (τ + t) + z i :=
        (Transfer.passage_pos (hreg i) hI).trans (Transfer.atPoint_stage (hreg i) htm)
      have hfw : f (chartPath ⟨Word.bare, Φ, α⟩ a τ (τ + t)) = e.η (τ + t) := by
        show localCoord Φ _ - z i = _
        change localCoord Φ (chartPath ⟨Word.bare, Φ, α⟩ a τ (τ + t)) = a.pos (τ + t) at hwp
        rw [hwp, hpos, add_sub_cancel_right]
      have hη' : e.η (τ + t) ∈ e.exterior τ := hfw ▸ hfm hwH
      have htip := slit_tip hgeo hsT hrec t htm hη'
      have h1 : o.inv ((e.inward τ).tip t)
          = q (chartPath ⟨Word.bare, Φ, α⟩ a τ (τ + t)) := by
        rw [htip, ← hfw, hqf' _ hwH]
      refine ⟨h1, fun hp => ?_⟩
      have h2 : o.inv o.poleImage = 0 := by
        show (o.poleImage * star o.z - o.poleImage * o.z) / (o.poleImage - o.poleImage) = 0
        rw [sub_self, div_zero]
      rw [hp, h2] at h1
      have h3 : 0 < (q (chartPath ⟨Word.bare, Φ, α⟩ a τ (τ + t))).im := hqH hwH
      rw [← h1, Complex.zero_im] at h3
      exact lt_irrefl _ h3
  unfold Reach
  refine ⟨idx, E, L, ?_⟩
  dsimp only
  rw [h1, h2]
  dsimp only
  rw [← hodef]
  exact ⟨husable, hou', hmatchM, hwin, hBv, hmatch, hmaps, hphi,
    fun fld => ⟨hfield fld, hsegment fld⟩⟩

end IGBlueprint.Lib.N27_3
