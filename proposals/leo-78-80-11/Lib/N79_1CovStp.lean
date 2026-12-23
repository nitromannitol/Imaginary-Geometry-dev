import IGBlueprint.Lib.N79_1CovHlf
import IGBlueprint.Lib.N79_1PosStaLaw
import IGBlueprint.Lib.N79_1Angle

/-!
# `CoverStep` of step 1a of 79.1

`coverStep`: the lines of the inner edge near a contact with the edge. Under the law of the steps this is `cover_times`; the laws of the two fields in the half
disc have the same null sets (`edge_equiv`), and the edge is the image of the real line under `ζ ↦ -iζ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Cov

open IGBlueprint IGBlueprint.Lib IGBlueprint.AnnularCut
open IGBlueprint.Lib.N5_2Fin (limL limR)
open IGBlueprint.Lib.N79_1Edge (halfBall rot halfD)
open IGBlueprint.Lib.N79_1PosSta (edgeWord edgeSteps_spec height_const jumps edge_equiv edgeField_meas halfDisc_eq mem_half)
open IGBlueprint.Lib.N79_1Pos (CoverStep capOut)

variable {c ε x : ℝ}

/-- **A line stopped at the half circle and turned**, with its clock. -/
theorem turned {L : Curve} (hL : L.Simple) (hs : L.start = pt (x:ℂ)) (ht : L.trace ⊆ closure half) (hx : |x + c| < ε) :
    ((L.through (halfD c ε)ᶜ).map (fun q => pt (-Complex.I * value q))).Simple ∧ 0 < L.firstTime (halfD c ε)ᶜ ∧
      ∃ ψ : ℝ → ℝ, MonotoneOn ψ (Icc 0 (L.firstTime (halfD c ε)ᶜ)) ∧ ψ 0 = 0 ∧ ψ (L.firstTime (halfD c ε)ᶜ) = 1 ∧
        (∀ w ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc 0 (L.firstTime (halfD c ε)ᶜ), ψ t = w) ∧
        ∀ t ∈ Icc 0 (L.firstTime (halfD c ε)ᶜ), ((L.through (halfD c ε)ᶜ).map (fun q => pt (-Complex.I * value q))).run (ψ t) = rot (L.run t) := by
  set T := L.firstTime (halfD c ε)ᶜ with hT
  have hpos : 0 < T := N79Edges.firstTime_pos hs ht hx
  have hTI : T ∈ Icc (0:ℝ) 1 := N15_3G1Cut.firstTime_mem _ _
  have hC : (L.through (halfD c ε)ᶜ).Simple := N4_5B.simple_part hL le_rfl hpos hTI.2
  have hC0 : (L.through (halfD c ε)ᶜ).run 0 = pt (x:ℂ) := (N1_1J.part_start _ _ _).trans hs
  have e : (L.through (halfD c ε)ᶜ).map (fun q => pt (-Complex.I * value q)) = (L.through (halfD c ε)ᶜ).map rot :=
    N79_1Edge.map_eq_rot fun t ht => N79_1Edge.ne_infty_of_mem (N79_1Edge.through_mem hx hC0 t ht)
  rw [e]
  refine ⟨N79_1Edge.rot_simple hC, hpos, ?_⟩
  obtain ⟨φ, hφ, hφr⟩ := N62_7Fin.map_clock hC (F := rot) N79_1Edge.continuous_rot.continuousOn
  have hd : ∀ t ∈ Icc 0 T, t / T ∈ Icc (0:ℝ) 1 := fun t ht => ⟨div_nonneg ht.1 hpos.le, (div_le_one hpos).2 ht.2⟩
  refine ⟨fun t => φ (t / T), fun t ht t' ht' h => hφ.mono (hd t ht) (hd t' ht') (by gcongr), by simp [hφ.zero], by simp only [div_self hpos.ne']; exact hφ.one, fun w hw => ?_, fun t ht => ?_⟩
  · obtain ⟨t, ht, rfl⟩ := hφ.surj hw
    exact ⟨T * t, ⟨mul_nonneg hpos.le ht.1, mul_le_of_le_one_right hpos.le ht.2⟩, by simp only [mul_div_cancel_left₀ _ hpos.ne']⟩
  · rw [hφr _ (hd t ht)]
    have h1 : (L.through (halfD c ε)ᶜ).run (t / T) = L.run (T * (t / T)) := N1_1.part_run L hTI (hd t ht)
    rw [h1, mul_div_cancel₀ _ hpos.ne']

/-- Images of arcs under such a clock. -/
theorem clock_image {E L : Curve} {T : ℝ} {ψ : ℝ → ℝ} (hm : MonotoneOn ψ (Icc 0 T)) (hψ : ∀ w ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc 0 T, ψ t = w)
    (h0 : 0 ≤ ψ 0) (h1 : ψ T ≤ 1) (hr : ∀ t ∈ Icc 0 T, E.run (ψ t) = rot (L.run t)) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    E.run '' Icc (ψ a) (ψ b) = rot '' (L.run '' Icc a b) := by
  have maT : a ∈ Icc 0 T := ⟨ha, hab.trans hb⟩
  have mbT : b ∈ Icc 0 T := ⟨ha.trans hab, hb⟩
  have hT : (0:ℝ) ≤ T := mbT.1.trans mbT.2
  apply Subset.antisymm
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨t, ht, rfl⟩ := hψ w ⟨(h0.trans (hm ⟨le_rfl, hT⟩ maT ha)).trans hw.1, hw.2.trans ((hm mbT ⟨hT, le_rfl⟩ hb).trans h1)⟩
    rcases le_total t a with e | e
    · have : ψ t = ψ a := le_antisymm (hm ht maT e) hw.1
      rw [this, hr a maT]; exact mem_image_of_mem _ ⟨a, ⟨le_rfl, hab⟩, rfl⟩
    rcases le_total b t with e' | e'
    · have : ψ t = ψ b := le_antisymm hw.2 (hm mbT ht e')
      rw [this, hr b mbT]; exact mem_image_of_mem _ ⟨b, ⟨hab, le_rfl⟩, rfl⟩
    · rw [hr t ht]; exact mem_image_of_mem _ ⟨t, ⟨e, e'⟩, rfl⟩
  · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    have mt : t ∈ Icc 0 T := ⟨ha.trans ht.1, ht.2.trans hb⟩
    rw [← hr t mt]
    exact mem_image_of_mem _ ⟨hm maT mt ht.1, hm mt mbT ht.2⟩

/-- The steps have no jump at the heights of the statement. -/
theorem steps_flat (p : PairParameters) {I : AnnularCut} (hI : I.marked) {y₀ : ℝ} (h1 : I.driver < y₀) (h2 : y₀ < I.driver + fullTurn) (h3 : y₀ ≠ I.force)
    (h4 : |y₀ - c| < ε) : limL (I.edgeSteps p c ε).value (-y₀) = limR (I.edgeSteps p c ε).value (-y₀) := by
  obtain ⟨-, hval⟩ := edgeSteps_spec p I c ε
  have hpi := Real.two_pi_pos
  have hf : I.force - I.driver ∈ Icc 0 fullTurn := hI.2.2.2.2.2.2.1
  unfold fullTurn at h2 hf
  have hj : y₀ ∉ jumps I := by
    rintro ⟨j, h | h⟩
    · have a1 : (0:ℝ) < j := by by_contra hn; rw [not_lt] at hn; nlinarith
      have a2 : (j:ℝ) < 1 := by by_contra hn; rw [not_lt] at hn; nlinarith
      have b1 : 0 < j := by exact_mod_cast a1
      have b2 : j < 1 := by exact_mod_cast a2
      omega
    · have a1 : (-1:ℝ) < j := by by_contra hn; rw [not_lt] at hn; nlinarith [hf.2]
      have a2 : (j:ℝ) < 1 := by by_contra hn; rw [not_lt] at hn; nlinarith [hf.1]
      have b1 : -1 < j := by exact_mod_cast a1
      have b2 : j < 1 := by exact_mod_cast a2
      have : j = 0 := by omega
      rw [this] at h; exact h3 (by simpa using h)
  have hc := (continuous_neg.tendsto (-y₀)).eventually (by rw [neg_neg]; exact height_const p I hj)
  obtain ⟨l1, l2⟩ := abs_lt.1 h4
  have hb : ∀ᶠ z in 𝓝 (-y₀), -z ∈ Ioo (c - 2*ε) (c + 2*ε) :=
    (continuous_neg.tendsto (-y₀)).eventually (by rw [neg_neg]; exact Ioo_mem_nhds (by linarith) (by linarith))
  have hn : ∀ᶠ z in 𝓝[≠] (-y₀), z ∉ (I.edgeSteps p c ε).changes := by
    have : ((((I.edgeSteps p c ε).changes : Set ℝ) \ {-y₀})ᶜ) ∈ 𝓝 (-y₀) :=
      (((I.edgeSteps p c ε).changes.finite_toSet.subset sdiff_subset).isClosed.isOpen_compl).mem_nhds fun h => h.2 rfl
    filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with z hz hz' h
    exact hz ⟨h, hz'⟩
  have hall : ∀ᶠ z in 𝓝[≠] (-y₀), (I.edgeSteps p c ε).value z = I.leftHeight p y₀ + π*chi p.q/2 := by
    filter_upwards [hn, nhdsWithin_le_nhds hb, nhdsWithin_le_nhds hc] with z a1 a2 a3
    rw [hval z a1, min_eq_right a2.2.le, max_eq_right a2.1.le, a3]
  exact (N5_2Fin.limL_eq (nhdsWithin_mono _ (fun z hz => ne_of_lt hz) hall)).trans
    (N5_2Fin.limR_eq (nhdsWithin_mono _ (fun z hz => ne_of_gt hz) hall)).symm

/-- **Part 1 of `OpeningStep`.** -/
theorem coverStep : CoverStep := by
  intro p I hp hI c ε y h0 hε hy hW
  obtain ⟨hv, -⟩ := edgeSteps_spec p I c ε
  set b := I.edgeSteps p c ε with hb
  set θ := pathAngle p true with hθ
  have hD : IsProbabilityMeasure b.law := N42_1Fin.prob_law hp.1 hv
  set F : ℝ → Fld (halfDisc c ε) → Curve := fun y' => Classical.epsilon (I.EdgeVersion p true c ε y') with hF
  have hver : ∀ y', |y' - c| < ε → (edgeWord p I true c ε y').ready → I.EdgeVersion p true c ε y' (F y') := fun y' h1 h2 =>
    Classical.epsilon_spec (HalfDiscLine.exists_stopped_line_reader hp.1 hv (-y') θ c ε h2
      (by rw [show -y' + c = -(y' - c) by ring, abs_neg]; exact h1))
  set E : ℝ → Fld (halfDisc c ε) → Curve := fun y' g => (F y' g).map (fun q => pt (-Complex.I * value q)) with hE
  -- the statement for a field of the half disc
  let Q : Fld (halfDisc c ε) → Prop := fun g => (E y g).Simple ∧ ∀ τ ∈ Ioo (0:ℝ) 1, ∀ y₀ : ℝ,
    (E y g).run τ = pt (y₀ * Complex.I) → I.driver < y₀ → y₀ < I.driver + fullTurn → y₀ ≠ I.force →
      |y₀ - c| < ε ∧ ∀ r : ℝ, 0 < r → ∃ y' : ℚ, |y' - y₀| < r ∧ |y' - c| < ε ∧ (edgeWord p I true c ε y').ready ∧
        ∃ a b : ℝ, 0 ≤ a ∧ a < τ ∧ τ < b ∧ b ≤ 1 ∧ ((E y g).part a b).subarc ((E y' g).through (capOut y' r))
  have hall : ∀ᵐ g ∂b.law, ∀ y' : ℚ, |(y':ℝ) - c| < ε → (edgeWord p I true c ε y').ready →
      F y' (restrictField (halfDisc c ε) g) = (b.line p.q (-y') θ g).through (halfD c ε)ᶜ ∧
        (b.line p.q (-y') θ g).start = pt ((-(y':ℝ) : ℝ):ℂ) ∧ (b.line p.q (-y') θ g).trace ⊆ closure half := by
    refine ae_all_iff.2 fun y' => ?_
    by_cases h1 : |(y':ℝ) - c| < ε
    swap
    · exact Eventually.of_forall fun _ h => absurd h h1
    by_cases h2 : (edgeWord p I true c ε y').ready
    swap
    · exact Eventually.of_forall fun _ _ h => absurd h h2
    filter_upwards [(hver y' h1 h2).2, N79Edges.ae_start_trace hp.1.1 hv (-(y':ℝ)) θ] with g a1 a2 _ _
    exact ⟨a1, a2⟩
  have hmain : ∀ᵐ g ∂b.law, Q (restrictField (halfDisc c ε) g) := by
    filter_upwards [cover_times hp.1 hv hW, (hver y hy hW).2, N79Edges.ae_start_trace hp.1.1 hv (-y) θ, hall] with g ⟨hL, hcov⟩ hFy ⟨hs, ht⟩ hall
    have hx : |-y + c| < ε := by rw [show -y + c = -(y - c) by ring, abs_neg]; exact hy
    set L := b.line p.q (-y) θ g with hLd
    obtain ⟨hES, hT0, ψ, m1, m2, m3, m4, m5⟩ := turned hL hs ht hx
    have hEy : E y (restrictField (halfDisc c ε) g) = (L.through (halfD c ε)ᶜ).map (fun q => pt (-Complex.I * value q)) := by
      show (F y _).map _ = _; rw [hFy]; rfl
    rw [← hEy] at hES m5
    set T := L.firstTime (halfD c ε)ᶜ with hTd
    have hT1 : T ≤ 1 := (N15_3G1Cut.firstTime_mem _ _).2
    refine ⟨hES, fun τ hτ y₀ hy₀ h1 h2 h3 => ?_⟩
    obtain ⟨u, hu, huτ⟩ := m4 τ (Ioo_subset_Icc_self hτ)
    have hu0 : 0 < u := lt_of_le_of_ne hu.1 fun e => by rw [← e, m2] at huτ; exact hτ.1.ne huτ
    have hu1 : u < T := lt_of_le_of_ne hu.2 fun e => by rw [e, m3] at huτ; exact hτ.2.ne huτ.symm
    have hLu : L.run u = realPt (-y₀) := by
      refine N79_1Edge.injective_rot ((m5 u hu).symm.trans ?_)
      rw [huτ, hy₀]
      show pt _ = pt (-Complex.I * ((-y₀ : ℝ):ℂ))
      congr 1; push_cast; ring
    have huD : L.run u ∈ halfD c ε := by
      by_contra hn
      exact absurd (N15_3G1Cut.firstTime_le ⟨hu.1, hu.2.trans hT1⟩ hn) (not_le.2 hu1)
    have hyc : |y₀ - c| < ε := by
      obtain ⟨ζ, ⟨-, hζ⟩, e⟩ := huD
      rw [hLu] at e
      rw [OnePoint.coe_injective e, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs, show -y₀ + c = -(y₀ - c) by ring, abs_neg] at hζ
      exact hζ
    refine ⟨hyc, fun r hr => ?_⟩
    set r₀ := min r ((ε - |y₀ - c|)/2) with hr₀
    have hr0 : 0 < r₀ := lt_min hr (by linarith)
    have hr1 : r₀ ≤ r := min_le_left _ _
    have hr2 : r₀ ≤ (ε - |y₀ - c|)/2 := min_le_right _ _
    obtain ⟨x', hx', hrd, hL', a, a', t, t', ha, hau, hua', ha'1, ha'T, h0t, htt', ht'f, heq⟩ :=
      hcov u ⟨hu0, hu1.trans_le hT1⟩ (-y₀) hLu (steps_flat p hI h1 h2 h3 hyc) r₀ hr0 T hu1
    -- the height of the second line
    obtain ⟨y', rfl⟩ : ∃ y' : ℚ, x' = -y' := ⟨-x', by ring⟩
    have ey : (((-y' : ℚ)) : ℝ) = -(y':ℝ) := by push_cast; ring
    rw [ey] at hx' hrd hL' ht'f heq
    have hy'1 : |(y':ℝ) - y₀| < r₀ := by rwa [show -(y':ℝ) - -y₀ = -((y':ℝ) - y₀) by ring, abs_neg] at hx'
    have hy'c : |(y':ℝ) - c| < ε := by
      have := abs_sub_le (y':ℝ) y₀ c
      linarith [abs_nonneg (y₀ - c)]
    refine ⟨y', hy'1.trans_le hr1, hy'c, hrd, ?_⟩
    obtain ⟨hF', hs', ht'⟩ := hall y' hy'c hrd
    set L' := b.line p.q (-(y':ℝ)) θ g with hLd'
    have hxx : |-(y':ℝ) + c| < ε := by rw [show -(y':ℝ) + c = -((y':ℝ) - c) by ring, abs_neg]; exact hy'c
    obtain ⟨hES', hT0', ψ', n1, n2, n3, n4, n5⟩ := turned hL' hs' ht' hxx
    have hEy' : E y' (restrictField (halfDisc c ε) g) = (L'.through (halfD c ε)ᶜ).map (fun q => pt (-Complex.I * value q)) := by
      show (F y' _).map _ = _; rw [hF']
    rw [← hEy'] at hES' n5
    set T' := L'.firstTime (halfD c ε)ᶜ with hTd'
    -- before `t'` the second line is in the small half disc
    have hin : ∀ w ∈ Ico 0 t', L'.run w ∈ pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ - ((-(y':ℝ) : ℝ):ℂ)‖ < r₀} := fun w hw => by
      by_contra hn
      exact absurd (N15_3G1Cut.firstTime_le ⟨hw.1, hw.2.le.trans (ht'f.trans (N15_3G1Cut.firstTime_mem _ _).2)⟩ hn) (not_le.2 (hw.2.trans_le ht'f))
    have ht'T : t' ≤ T' := by
      refine le_csInf (insert_nonempty _ _) ?_
      rintro w (rfl | ⟨hw, hwA⟩)
      · exact ht'f.trans (N15_3G1Cut.firstTime_mem _ _).2
      by_contra hn
      refine hwA ?_
      obtain ⟨ζ, ⟨g1, g2⟩, e⟩ := hin w ⟨hw.1, not_le.1 hn⟩
      refine ⟨ζ, ⟨g1, ?_⟩, e⟩
      have e1 : ζ + c = (ζ - ((-(y':ℝ) : ℝ):ℂ)) + ((-(y':ℝ) + c : ℝ):ℂ) := by push_cast; ring
      rw [e1]
      refine (norm_add_le _ _).trans_lt ?_
      rw [Complex.norm_real, Real.norm_eq_abs, show -(y':ℝ) + c = -((y':ℝ) - c) by ring, abs_neg]
      have := abs_sub_le (y':ℝ) y₀ c
      linarith
    have maT : a ∈ Icc 0 T := ⟨ha, (hau.trans hu1).le⟩
    have ma'T : a' ∈ Icc 0 T := ⟨ha.trans (hau.trans hua').le, ha'T.le⟩
    have mtT : t ∈ Icc 0 T' := ⟨h0t, htt'.le.trans ht'T⟩
    have mt'T : t' ∈ Icc 0 T' := ⟨h0t.trans htt'.le, ht'T⟩
    have m0T : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, hT0.le⟩
    have mTT : T ∈ Icc 0 T := ⟨hT0.le, le_rfl⟩
    have n0T : (0:ℝ) ∈ Icc 0 T' := ⟨le_rfl, hT0'.le⟩
    have nTT : T' ∈ Icc 0 T' := ⟨hT0'.le, le_rfl⟩
    have hT1' : T' ≤ 1 := (N15_3G1Cut.firstTime_mem _ _).2
    have hstrict : ∀ {s s'}, s ∈ Icc 0 T → s' ∈ Icc 0 T → s < s' → ψ s < ψ s' := fun {s s'} k1 k2 k3 => by
      refine lt_of_le_of_ne (m1 k1 k2 k3.le) fun e => k3.ne (hL ⟨k1.1, k1.2.trans hT1⟩ ⟨k2.1, k2.2.trans hT1⟩ (N79_1Edge.injective_rot ?_))
      rw [← m5 s k1, ← m5 s' k2, e]
    have hstrict' : ψ' t < ψ' t' := by
      refine lt_of_le_of_ne (n1 mtT mt'T htt'.le) fun e => htt'.ne (hL' ⟨mtT.1, mtT.2.trans hT1'⟩ ⟨mt'T.1, mt'T.2.trans hT1'⟩ (N79_1Edge.injective_rot ?_))
      rw [← n5 t mtT, ← n5 t' mt'T, e]
    have p0 : 0 ≤ ψ a := m2 ▸ m1 m0T maT ha
    have p1 : ψ a' ≤ 1 := m3 ▸ m1 ma'T mTT ha'T.le
    have q0 : 0 ≤ ψ' t := n2 ▸ n1 n0T mtT h0t
    have q1 : ψ' t' ≤ 1 := n3 ▸ n1 mt'T nTT ht'T
    have himg : L.run '' Icc a a' = L'.run '' Icc t t' := by
      have := congrArg Curve.trace heq
      rwa [N15_1.trace_part _ ha (hau.trans hua').le ha'1, N15_1.trace_part _ h0t htt'.le (ht'T.trans hT1')] at this
    have hst : L.run a = L'.run t := by
      have := congrArg Curve.start heq
      rwa [N31_6.start_part, N31_6.start_part] at this
    have hpart : (E y (restrictField (halfDisc c ε) g)).part (ψ a) (ψ a') = (E y' (restrictField (halfDisc c ε) g)).part (ψ' t) (ψ' t') := by
      refine N15_8Fin.part_eq_of hES hES' p0 (hstrict maT ma'T (hau.trans hua')) p1 q0 hstrict' q1 (by rw [m5 a maT, n5 t mtT, hst]) ?_
      rw [clock_image m1 m4 m2.ge m3.le m5 ha (hau.trans hua').le ha'T.le, clock_image n1 n4 n2.ge n3.le n5 h0t htt'.le ht'T, himg]
    refine ⟨ψ a, ψ a', p0, huτ ▸ hstrict maT hu hau, huτ ▸ hstrict hu ma'T hua', p1, ?_⟩
    rw [hpart]
    have hft : ψ' t' ≤ (E y' (restrictField (halfDisc c ε) g)).firstTime (capOut y' r) := by
      refine le_csInf (insert_nonempty _ _) ?_
      rintro w (rfl | ⟨hw, hwA⟩)
      · exact q1
      by_contra hn
      refine hwA ?_
      obtain ⟨s, hs, rfl⟩ := n4 w hw
      have hst' : s < t' := by
        by_contra h
        exact hn (n1 mt'T hs (not_lt.1 h))
      obtain ⟨ζ, ⟨g1, g2⟩, e⟩ := hin s ⟨hs.1, hst'⟩
      rw [n5 s hs, ← e]
      refine ⟨-Complex.I * ζ, ⟨by simpa using g1, ?_⟩, rfl⟩
      have e1 : -Complex.I * ζ - (y':ℝ) * Complex.I = -Complex.I * (ζ - ((-(y':ℝ) : ℝ):ℂ)) := by push_cast; ring
      rw [e1, norm_mul, norm_neg, Complex.norm_I, one_mul]
      exact g2.trans_le hr1
    exact N79_1Pos.part_subarc _ q0 hstrict'.le hft (q0.trans_lt (hstrict'.trans_le hft))
  have hle : halfDisc c ε ≤ hWin := by rw [halfDisc_eq]; exact fun z hz => (mem_half.1 hz).2
  have h1 : ∀ᵐ k ∂b.law.map (restrictField (halfDisc c ε)), Q k := N79_1Angle.ae_map_of_ae (N79Transfer.measurable_restrict hle) hmain
  exact ae_of_ae_map (edgeField_meas (p := p) (c := c) hI h0 hε).aemeasurable ((edge_equiv p hI h0 hε).1.ae_le h1)

end IGBlueprint.Lib.N79_1Cov
