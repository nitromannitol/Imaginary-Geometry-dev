import IGBlueprint.Lib.N27_3ArmInverse
import IGBlueprint.Lib.N27_3PanelDefs
import IGBlueprint.Lib.N27_3CapWitness
import IGBlueprint.Lib.N27_3GateData
import IGBlueprint.Lib.N27_3JointDefs
import IGBlueprint.Lib.N27_4GateReady

/-! Piece 5 of the arm lemma of node 27.3: the gate launch whose embedding is the inverse of a
collar map and whose argument is the argument of the derivative of that inverse. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Function
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1.Q025 IGBlueprint.Lib.N27_1.Q025.Items

variable {k : ℝ}

/-- Near a point of the half plane or of the flat, `q` covers a neighborhood of its image
inside the closed half plane. -/
private theorem collar_near {q : ℂ → ℂ} {r ρ : ℝ} (hq : CollarMap q r) (hρ : 0 < ρ)
    (hρr : ρ ≤ r) {u : ℂ} (hu : u ∈ H ∪ Complex.ofReal '' Ioo (-ρ) ρ) {W : Set ℂ}
    (hW : W ∈ 𝓝 u) :
    ∀ᶠ v in 𝓝 (q u), 0 ≤ v.im →
      ∃ w ∈ W, w ∈ H ∪ Complex.ofReal '' Ioo (-ρ) ρ ∧ q w = v := by
  have hr : 0 < r := hρ.trans_le hρr
  have hsubF : H ∪ Complex.ofReal '' Ioo (-ρ) ρ ⊆ H ∪ Complex.ofReal '' Ioo (-r) r :=
    union_subset_union_right _ (image_mono (Ioo_subset_Ioo (neg_le_neg hρr) hρr))
  obtain ⟨V, hVo, huV, hVW, hV⟩ : ∃ V : Set ℂ, IsOpen V ∧ u ∈ V ∧ V ⊆ W ∧
      ∀ w ∈ V, 0 ≤ (q w).im → w ∈ H ∪ Complex.ofReal '' Ioo (-ρ) ρ := by
    rcases hu with hu | ⟨t, ht, rfl⟩
    · exact ⟨interior W ∩ H, isOpen_interior.inter isOpen_halfPlane,
        ⟨mem_interior_iff_mem_nhds.2 hW, hu⟩, inter_subset_left.trans interior_subset,
        fun w hw _ => Or.inl hw.2⟩
    have htr : t ∈ Ioo (-r) r := ⟨lt_of_le_of_lt (neg_le_neg hρr) ht.1, ht.2.trans_le hρr⟩
    have hdb : DifferentiableOn ℂ q (ball 0 r) := hq.diff.mono subset_union_right
    have htb : (t : ℂ) ∈ ball (0 : ℂ) r := ofReal_mem_ball htr
    have hc : ContinuousAt (deriv q) t :=
      (hdb.deriv isOpen_ball).continuousOn.continuousAt (isOpen_ball.mem_nhds htb)
    obtain ⟨d, hd, hdq⟩ := (hq.real t htr).2
    have h1 : ∀ᶠ w in 𝓝 (t : ℂ), 0 < (deriv q w).re := by
      refine (Complex.continuous_re.continuousAt.comp hc).eventually (lt_mem_nhds ?_)
      simp [hdq, hd]
    have h2 : ∀ᶠ w : ℂ in 𝓝 (t : ℂ), w.re ∈ Ioo (-ρ) ρ :=
      Complex.continuous_re.continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds (by simpa using ht))
    obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhds_iff.1
      (inter_mem (inter_mem h1 h2) (inter_mem hW (isOpen_ball.mem_nhds htb)))
    refine ⟨ball t δ, isOpen_ball, mem_ball_self hδ, fun w hw => (hδs hw).2.1,
      fun w hw him => ?_⟩
    have hre : w.re ∈ Ioo (-ρ) ρ := (hδs hw).1.2
    have hre' : w.re ∈ Ioo (-r) r :=
      ⟨lt_of_le_of_lt (neg_le_neg hρr) hre.1, hre.2.trans_le hρr⟩
    have hwim : 0 ≤ w.im := by
      by_contra hneg
      have hvim : w.im < 0 := not_le.1 hneg
      have hseg : ∀ y ∈ Icc w.im 0, (w.re : ℂ) + y * Complex.I ∈ ball (t : ℂ) δ := by
        intro y hy
        have h3 : |y| ≤ |w.im| := by
          rw [abs_of_nonpos hy.2, abs_of_neg hvim]
          exact neg_le_neg hy.1
        rw [mem_ball, dist_eq_norm]
        refine lt_of_le_of_lt ?_ (mem_ball_iff_norm.1 hw)
        rw [Complex.norm_def, Complex.norm_def]
        refine Real.sqrt_le_sqrt ?_
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
          Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero,
          zero_add]
        have h4 := sq_le_sq.2 h3
        nlinarith [h4]
      have hder : ∀ y ∈ Icc w.im 0, HasDerivAt
          (fun y : ℝ => (q ((w.re : ℂ) + y * Complex.I)).im)
          (deriv q ((w.re : ℂ) + y * Complex.I)).re y := by
        intro y hy
        have hz := (hδs (hseg y hy)).2.2
        have h3 : HasDerivAt q (deriv q ((w.re : ℂ) + y * Complex.I))
            ((w.re : ℂ) + y * Complex.I) :=
          (hdb.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
        have h4 : HasDerivAt (fun y : ℝ => (w.re : ℂ) + y * Complex.I) Complex.I y := by
          simpa using ((hasDerivAt_id y).ofReal_comp.mul_const Complex.I).const_add (w.re : ℂ)
        have h5 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt y (h3.comp y h4)
        simpa [Function.comp_def, Complex.mul_im] using h5
      have hmono : StrictMonoOn (fun y : ℝ => (q ((w.re : ℂ) + y * Complex.I)).im)
          (Icc w.im 0) :=
        strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
          (f' := fun y => (deriv q ((w.re : ℂ) + y * Complex.I)).re)
          (fun y hy => (hder y hy).continuousAt.continuousWithinAt)
          (fun y hy => (hder y (interior_subset hy)).hasDerivWithinAt)
          (fun y hy => (hδs (hseg y (interior_subset hy))).1.1)
      have h3 := hmono (left_mem_Icc.2 hvim.le) (right_mem_Icc.2 hvim.le) hvim
      simp only [Complex.re_add_im, Complex.ofReal_zero, zero_mul, add_zero] at h3
      rw [(hq.real _ hre').1] at h3
      exact absurd him (not_le.2 h3)
    rcases hwim.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨w.re, hre, Complex.ext (by simp) (by simp [← h])⟩
  have han : AnalyticAt ℂ q u := by
    refine hq.diff.analyticAt ((isOpen_halfPlane.union isOpen_ball).mem_nhds ?_)
    rcases hu with h | ⟨t, ht, rfl⟩
    · exact Or.inl h
    · exact Or.inr (ofReal_mem_ball
        ⟨lt_of_le_of_lt (neg_le_neg hρr) ht.1, ht.2.trans_le hρr⟩)
  have hnc : ¬ ∀ᶠ w in 𝓝 u, q w = q u := by
    intro h
    have hline : Tendsto (fun s : ℝ => u + s * Complex.I) (𝓝[>] 0) (𝓝 u) := by
      have hc : Continuous fun s : ℝ => u + s * Complex.I := by fun_prop
      have h0 := hc.tendsto 0
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    obtain ⟨s, hs, hs0⟩ := ((hline.eventually h).and self_mem_nhdsWithin).exists
    have huim : 0 ≤ u.im := by
      rcases hu with h | ⟨t, _, rfl⟩
      · exact le_of_lt h
      · simp
    have hsH : u + s * Complex.I ∈ H := by
      show 0 < (u + s * Complex.I).im
      have : (0 : ℝ) < s := hs0
      simp
      linarith
    have h1 := congrArg Complex.im (hq.inj (Or.inl hsH) (hsubF hu) hs)
    have : (0 : ℝ) < s := hs0
    simp at h1
    linarith
  have hmap := han.eventually_constant_or_nhds_le_map_nhds.resolve_left hnc
  have himg : q '' V ∈ 𝓝 (q u) := hmap (image_mem_map (hVo.mem_nhds huV))
  filter_upwards [himg] with v hv him
  obtain ⟨w, hw, rfl⟩ := hv
  exact ⟨w, hVW hw, hV w hw him, rfl⟩

private theorem launch_bare_marks : Word.bare.marks = {0} := by
  have h1 : IsEmpty (Fin Word.bare.left.length) := inferInstanceAs (IsEmpty (Fin 0))
  have h2 : IsEmpty (Fin Word.bare.right.length) := inferInstanceAs (IsEmpty (Fin 0))
  show insert (0 : ℝ) (range Word.bare.xL ∪ range Word.bare.xR) = {0}
  rw [range_eq_empty, range_eq_empty, union_empty, insert_empty_eq]

private theorem launch_bare_heights (k x : ℝ) :
    Word.bare.heights k x = if x < 0 then -lam k else lam k := by
  have h1 : IsEmpty (Fin Word.bare.left.length) := inferInstanceAs (IsEmpty (Fin 0))
  have h2 : IsEmpty (Fin Word.bare.right.length) := inferInstanceAs (IsEmpty (Fin 0))
  unfold Word.heights InteractingSLE.forceBoundaryData
  simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.sum_empty, add_zero, mul_one]
  rfl

/-- The heights of a word are constant on each side of `0` up to the first other mark. -/
private theorem launch_heights_const (w : Word) (k : ℝ)
    (hm : ∀ m ∈ w.marks, m ≠ 0 → 1 / 4 ≤ |m|) {u u' : ℝ}
    (hu : u ∈ Ioo (-(1 / 4) : ℝ) (1 / 4)) (hu' : u' ∈ Ioo (-(1 / 4) : ℝ) (1 / 4))
    (hs : u < 0 ∧ u' < 0 ∨ 0 < u ∧ 0 < u') : w.heights k u = w.heights k u' := by
  have key : ∀ m ∈ w.marks, (u < m ↔ u' < m) ∧ (m ≤ u ↔ m ≤ u') := by
    intro m hmw
    by_cases h0 : m = 0
    · subst h0
      rcases hs with ⟨a, b⟩ | ⟨a, b⟩
      · exact ⟨iff_of_true a b, iff_of_false (not_le.2 a) (not_le.2 b)⟩
      · exact ⟨iff_of_false a.not_gt b.not_gt, iff_of_true a.le b.le⟩
    · rcases le_abs.1 (hm m hmw h0) with h | h
      · exact ⟨iff_of_true (by linarith [hu.2]) (by linarith [hu'.2]),
          iff_of_false (by linarith [hu.2]) (by linarith [hu'.2])⟩
      · exact ⟨iff_of_false (by linarith [hu.1]) (by linarith [hu'.1]),
          iff_of_true (by linarith [hu.1]) (by linarith [hu'.1])⟩
  have hL : ∀ i, u < w.xL i ↔ u' < w.xL i := fun i =>
    (key _ (mem_insert_of_mem _ (Or.inl (mem_range_self i)))).1
  have hR : ∀ i, w.xR i ≤ u ↔ w.xR i ≤ u' := fun i =>
    (key _ (mem_insert_of_mem _ (Or.inr (mem_range_self i)))).2
  have h0 : u < 0 ↔ u' < 0 := by
    rcases hs with ⟨a, b⟩ | ⟨a, b⟩
    · exact iff_of_true a b
    · exact iff_of_false a.not_gt b.not_gt
  unfold Word.heights InteractingSLE.forceBoundaryData
  simp only [h0, hL, hR]

/-- The gate word of an arm has no mark within `1/4` of its start other than `0`. -/
private theorem launch_gate_marks (k : ℝ) (sw : Bool) (θ : Fin 2 → ℝ) (j : Fin 2 → ℤ)
    (i : Fin 2) (α : ℝ) :
    ∀ m ∈ ((armGate k sw θ j).steps.word k (spot sw i) α).marks, m ≠ 0 → 1 / 4 ≤ |m| := by
  intro m hm hm0
  rw [N42_1WordField.word_marks] at hm
  have hx : spot sw i = 0 ∨ spot sw i = 1 := by
    unfold spot
    cases sw == decide (i = 0) <;> simp
  have hch : ∀ y ∈ InteractingSLE.PiecewiseConstantBoundaryData.jumpSet
      (armGate k sw θ j).steps.value (armGate k sw θ j).steps.changes,
      y = 0 ∨ y = 1 / 2 ∨ y = 1 := by
    intro y hy
    have h := (Finset.mem_filter.1 hy).1
    simpa [armGate, gateOf, gateSteps] using h
  have key : ∀ y x : ℝ, (x = 0 ∨ x = 1) → (y = 0 ∨ y = 1 / 2 ∨ y = 1) → y - x ≠ 0 →
      1 / 4 ≤ |y - x| := by
    intro y x hx hy h
    have h1 : y - x = -1 ∨ y - x = -(1 / 2) ∨ y - x = 1 / 2 ∨ y - x = 1 := by
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd (sub_self _) h
      · exact Or.inr (Or.inr (Or.inl (sub_zero _)))
      · exact Or.inr (Or.inr (Or.inr (sub_zero _)))
      · exact Or.inl (zero_sub _)
      · exact Or.inr (Or.inl (by ring))
      · exact absurd (sub_self _) h
    rw [le_abs]
    rcases h1 with h1 | h1 | h1 | h1 <;> rw [h1]
    · exact Or.inr (by norm_num)
    · exact Or.inr (by norm_num)
    · exact Or.inl (by norm_num)
    · exact Or.inl (by norm_num)
  rcases hm with rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩
  · exact absurd rfl hm0
  · revert hm0
    refine Fin.cases ?_ (fun n => ?_) n
    · intro h
      exact absurd rfl h
    · intro h
      exact key _ _ hx (hch _ (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem _ _ _)).1) h
  · revert hm0
    refine Fin.cases ?_ (fun n => ?_) n
    · intro h
      exact absurd rfl h
    · intro h
      exact key _ _ hx (hch _ (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem _ _ _)).1) h

/-- Step 5: the gate launch built from the inverse of a collar map. -/
theorem ownArm_launch (hk : flowing k) (sw : Bool) (θ : Fin 2 → ℝ) (j : Fin 2 → ℤ) (i : Fin 2)
    {q : ℂ → ℂ} {r ρ : ℝ} (hq : CollarMap q r) (hρ : 0 < ρ) (hρr : ρ ≤ r) (hρ4 : ρ ≤ 1/4)
    {N : Nest} (hN : N.valid)
    (hNq : closure (points N.outer.inside) ⊆ q '' (H ∪ Complex.ofReal '' Ioo (-ρ) ρ))
    {F : ℂ → ℂ} {A : ℂ → ℝ} (hF : EqOn F (Function.invFunOn q H) (q '' H))
    (hA : Lift (q '' H) F A) (hA0 : Tendsto A (𝓝[q '' H] 0) (𝓝 0)) :
    ∃ B : Launch,
      B.word = (armGate k sw θ j).steps.word k (spot sw i) (θ i - fullTurn * j i) ∧
      B.valid N ∧ baseLaunch.matchesOn N k B ∧
      EqOn F (localCoord B.embed) (points N.middle.inside) ∧
      EqOn A B.arg (points N.middle.inside) ∧
      (∀ v ∈ closure (onSphere N.outer.inside), value v ∈ QuantumZipper.Hbar ∧
        Tendsto (fun w => pt (F w)) (𝓝[IGBlueprint.H] (value v)) (𝓝 (B.embed v))) ∧
      (∀ w ∈ H ∪ Complex.ofReal '' Ioo (-ρ) ρ, q w ∈ closure (points N.outer.inside) →
        B.embed (pt (q w)) = pt w) ∧
      ∃ C : Set ℂ, IsCompact C ∧
        C ⊆ H ∪ Complex.ofReal '' Ioo (spot sw i - ρ) (spot sw i + ρ) ∧
        MapsTo (fun w => localCoord B.embed w + (spot sw i : ℂ)) (points N.middle.inside) C  := by
  have hr : 0 < r := hρ.trans_le hρr
  have hsubF : H ∪ Complex.ofReal '' Ioo (-ρ) ρ ⊆ H ∪ Complex.ofReal '' Ioo (-r) r :=
    union_subset_union_right _ (image_mono (Ioo_subset_Ioo (neg_le_neg hρr) hρr))
  have hinj : InjOn q (H ∪ Complex.ofReal '' Ioo (-ρ) ρ) := hq.inj.mono hsubF
  have hinjH : InjOn q H := hinj.mono subset_union_left
  have htr : ∀ t ∈ Ioo (-ρ) ρ, t ∈ Ioo (-r) r := fun t ht =>
    ⟨lt_of_le_of_lt (neg_le_neg hρr) ht.1, ht.2.trans_le hρr⟩
  have hflat : ∀ t ∈ Ioo (-ρ) ρ, (t : ℂ) ∈ H ∪ Complex.ofReal '' Ioo (-ρ) ρ := fun t ht =>
    Or.inr (mem_image_of_mem _ ht)
  obtain ⟨G, hG⟩ : ∃ G : ℂ → ℂ, G = invFunOn q (H ∪ Complex.ofReal '' Ioo (-ρ) ρ) := ⟨_, rfl⟩
  have hGq : ∀ u ∈ H ∪ Complex.ofReal '' Ioo (-ρ) ρ, G (q u) = u := fun u hu => by
    rw [hG]
    exact hinj.leftInvOn_invFunOn hu
  have hqim : ∀ u ∈ H ∪ Complex.ofReal '' Ioo (-ρ) ρ, 0 ≤ (q u).im := by
    rintro u (hu | ⟨t, ht, rfl⟩)
    · exact le_of_lt (show 0 < (q u).im from hq.mapsH hu)
    · exact (hq.real t (htr t ht)).1.ge
  have hGmaps : MapsTo G (q '' (H ∪ Complex.ofReal '' Ioo (-ρ) ρ))
      (H ∪ Complex.ofReal '' Ioo (-ρ) ρ) := by
    rintro _ ⟨u, hu, rfl⟩
    rw [hGq u hu]
    exact hu
  have hGc : ContinuousOn G (q '' (H ∪ Complex.ofReal '' Ioo (-ρ) ρ)) := by
    rintro _ ⟨u, hu, rfl⟩
    rw [ContinuousWithinAt, hGq u hu]
    intro W hW
    rw [mem_map, mem_nhdsWithin_iff_eventually]
    filter_upwards [collar_near hq hρ hρr hu hW] with v hv hvS
    obtain ⟨u', hu', rfl⟩ := hvS
    obtain ⟨w, hwW, hw, hwq⟩ := hv (hqim u' hu')
    show G (q u') ∈ W
    rw [← hwq, hGq w hw]
    exact hwW
  obtain ⟨U, hU⟩ : ∃ U : Set ℂ, U = points N.outer.inside := ⟨_, rfl⟩
  have hUo : IsOpen U := by
    rw [hU]
    exact N.outer.inside.isOpen
  have hpt : Topology.IsOpenEmbedding pt := OnePoint.isOpenEmbedding_coe
  have hON : onSphere N.outer.inside = pt '' U := by
    rw [hU]
    rfl
  obtain ⟨-, -, -, -, -, hcomp, hfr, hpole⟩ := hN.2.2.1
  rw [hON] at hcomp hfr hpole
  have hclos : closure (pt '' U) = pt '' closure U := by
    refine Subset.antisymm (fun p hp => ?_) (image_closure_subset_closure_image hpt.continuous)
    induction p using OnePoint.rec with
    | infty => exact absurd hp hpole
    | coe z =>
      refine ⟨z, ?_, rfl⟩
      have h : z ∈ pt ⁻¹' closure (pt '' U) := hp
      rwa [hpt.isOpenMap.preimage_closure_eq_closure_preimage hpt.continuous,
        hpt.injective.preimage_image] at h
  have hK : IsCompact (closure U) := by
    rw [hpt.isInducing.isCompact_iff, ← hclos]
    exact isClosed_closure.isCompact
  have hUH : U ⊆ H := by
    intro z hz
    obtain ⟨y, -, hy⟩ := hcomp
    have h1 : pt z ∈ half \ N.outer.edge.trace := by
      have h2 : pt z ∈ pt '' U := mem_image_of_mem _ hz
      rw [hy] at h2
      exact connectedComponentIn_subset _ _ h2
    obtain ⟨z', hz', h2⟩ := h1.1
    exact hpt.injective h2 ▸ hz'
  have hNq' : closure U ⊆ q '' (H ∪ Complex.ofReal '' Ioo (-ρ) ρ) := by
    rw [hU]
    exact hNq
  have hUqH : U ⊆ q '' H := by
    intro z hz
    obtain ⟨u, hu, rfl⟩ := hNq' (subset_closure hz)
    rcases hu with hu | ⟨t, ht, rfl⟩
    · exact mem_image_of_mem _ hu
    · have h1 : 0 < (q t).im := hUH hz
      rw [(hq.real t (htr t ht)).1] at h1
      exact absurd h1 (lt_irrefl _)
  have hqHS : q '' H ⊆ q '' (H ∪ Complex.ofReal '' Ioo (-ρ) ρ) := image_mono subset_union_left
  have hFq : ∀ u ∈ H, F (q u) = u := fun u hu => by
    rw [hF (mem_image_of_mem _ hu), hinjH.leftInvOn_invFunOn hu]
  have hFG : EqOn F G (q '' H) := by
    rintro _ ⟨u, hu, rfl⟩
    rw [hFq u hu, hGq u (Or.inl hu)]
  have hder : ∀ z ∈ U, HasDerivAt G (deriv F z) z := by
    intro z hz
    have h2 : DifferentiableAt ℂ F z :=
      differentiableAt_of_deriv_ne_zero (hA.2 z (hUqH hz)).1
    refine h2.hasDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [hUo.mem_nhds hz] with w hw
    exact (hFG (hUqH hw)).symm
  obtain ⟨L, hL, hL0⟩ := exists_collarLift hr hq
  have hAL : ∀ u ∈ H, A (q u) = -L u := by
    have hft : fullTurn ≠ 0 := by
      unfold fullTurn
      positivity
    have hint : ∀ u ∈ H, ∃ n : ℤ, (A (q u) + L u) / fullTurn = n := by
      intro u hu
      have hz : q u ∈ q '' H := mem_image_of_mem _ hu
      have hF1 : DifferentiableAt ℂ F (q u) :=
        differentiableAt_of_deriv_ne_zero (hA.2 _ hz).1
      have hq1 : DifferentiableAt ℂ q u :=
        (hq.diff.mono subset_union_left).differentiableAt (isOpen_halfPlane.mem_nhds hu)
      have h1 : HasDerivAt (F ∘ q) (deriv F (q u) * deriv q u) u :=
        hF1.hasDerivAt.comp u hq1.hasDerivAt
      have h2 : HasDerivAt (F ∘ q) 1 u := by
        refine (hasDerivAt_id u).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_halfPlane.mem_nhds hu] with w hw
        exact hFq w hw
      have h3 := h1.unique h2
      have h4 : ((‖deriv F (q u)‖ : ℂ)) * (‖deriv q u‖ : ℂ) = 1 := by
        have h := congrArg norm h3
        rw [norm_mul, norm_one] at h
        exact_mod_cast h
      have ea := (hA.2 _ hz).2
      have eb := (hL.2 u hu).2
      have h5 : cis (A (q u)) * cis (L u) = 1 := by
        calc cis (A (q u)) * cis (L u)
            = ((‖deriv F (q u)‖ : ℂ) * (‖deriv q u‖ : ℂ)) * (cis (A (q u)) * cis (L u)) := by
              rw [h4, one_mul]
          _ = ((‖deriv F (q u)‖ : ℂ) * cis (A (q u))) * ((‖deriv q u‖ : ℂ) * cis (L u)) := by
              ring
          _ = deriv F (q u) * deriv q u := by rw [← ea, ← eb]
          _ = 1 := h3
      have h6 : Complex.exp (((A (q u) + L u : ℝ) : ℂ) * Complex.I) = 1 := by
        rw [← h5]
        unfold cis
        rw [← Complex.exp_add]
        push_cast
        ring_nf
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h6
      refine ⟨n, ?_⟩
      have h7 := congrArg Complex.im hn
      simp at h7
      rw [h7]
      unfold fullTurn
      field_simp
    have hHc : IsPreconnected H := (convex_halfSpace_im_gt 0).isPreconnected
    have hgc : ContinuousOn (fun u => (A (q u) + L u) / fullTurn) H :=
      ((hA.1.comp (hq.diff.mono subset_union_left).continuousOn (mapsTo_image q H)).add
        hL.1).div_const _
    have hne : (𝓝[H] (0 : ℂ)).NeBot := by
      refine mem_closure_iff_nhdsWithin_neBot.1 ?_
      show (0 : ℂ) ∈ closure {z : ℂ | 0 < z.im}
      rw [Complex.closure_setOf_lt_im]
      simp
    have hlim : Tendsto (fun u => (A (q u) + L u) / fullTurn) (𝓝[H] 0)
        (𝓝 ((0 + 0) / fullTurn)) := by
      have h1 : Tendsto q (𝓝[H] 0) (𝓝[q '' H] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have hc : ContinuousAt q 0 := hq.diff.continuousOn.continuousAt
            ((isOpen_halfPlane.union isOpen_ball).mem_nhds (Or.inr (mem_ball_self hr)))
          have h := hc.tendsto
          rw [hq.zero] at h
          exact h.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with w hw
          exact mem_image_of_mem _ hw
      have h2 := hL0 0 ⟨neg_lt_zero.2 hr, hr⟩
      rw [Complex.ofReal_zero] at h2
      exact ((hA0.comp h1).add h2).div_const _
    intro u hu
    have h0 : (A (q u) + L u) / fullTurn = (0 + 0) / fullTurn := by
      refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact eq_of_isPreconnected_of_int hHc hgc hint hu hw
    have h1 := (div_left_inj' hft).1 h0
    linarith
  have hAflat : ∀ t ∈ Ioo (-ρ) ρ, Tendsto A (𝓝[U] (q t)) (𝓝 0) := by
    intro t ht
    have h1 : Tendsto G (𝓝[U] (q t)) (𝓝[H] (t : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h : ContinuousWithinAt G (q '' (H ∪ Complex.ofReal '' Ioo (-ρ) ρ)) (q t) :=
          hGc (q t) (mem_image_of_mem q (hflat t ht))
        rw [ContinuousWithinAt, hGq _ (hflat t ht)] at h
        exact h.mono_left (nhdsWithin_mono _ (hUqH.trans hqHS))
      · filter_upwards [self_mem_nhdsWithin] with w hw
        obtain ⟨u, hu, rfl⟩ := hUqH hw
        rw [hGq u (Or.inl hu)]
        exact hu
    have h2 := ((hL0 t (htr t ht)).comp h1).neg
    rw [neg_zero] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    obtain ⟨u, hu, rfl⟩ := hUqH hw
    show -L (G (q u)) = A (q u)
    rw [hGq u (Or.inl hu), hAL u hu]
  have hk0 : 0 < k := hk.1
  have hgv := armGate_valid k sw θ j
  have hfree : (armGate k sw θ j).freeAt k (spot sw i) (θ i - fullTurn * j i) := by
    obtain ⟨-, -, h1, h2⟩ := hgv
    have hs : (armGate k sw θ j).x = spot sw 0 ∧ (armGate k sw θ j).y = spot sw 1 :=
      gateOf_spot k sw (θ 0 - fullTurn * j 0) (θ 1 - fullTurn * j 1)
    fin_cases i
    · rw [hs.1] at h1
      exact h1
    · rw [hs.2] at h2
      exact h2
  obtain ⟨w, hw⟩ : ∃ w : Word,
      w = (armGate k sw θ j).steps.word k (spot sw i) (θ i - fullTurn * j i) := ⟨_, rfl⟩
  have hready : w.ready := by
    rw [hw]
    exact N27_4.freeAt_word_ready hk0 hgv.1 hfree
  have hm : ∀ m ∈ w.marks, m ≠ 0 → 1 / 4 ≤ |m| := by
    rw [hw]
    exact launch_gate_marks k sw θ j i _
  have hheights : ∀ u ∈ Ioo (-(1 / 4) : ℝ) (1 / 4), u ≠ 0 →
      w.heights k u = if u < 0 then -lam k else lam k := by
    intro u hu hu0
    obtain ⟨r1, hr1, hht, -⟩ := N27_4.freeAt_word_heights hk0 hgv.1 hfree
    rw [← hw] at hht
    have hmin : 0 < min r1 (1 / 4) := lt_min hr1 (by norm_num)
    have hm1 : min r1 (1 / 4) ≤ r1 := min_le_left _ _
    have hm2 : min r1 (1 / 4) ≤ 1 / 4 := min_le_right _ _
    rcases hu0.lt_or_gt with h | h
    · have h' : -(min r1 (1 / 4) / 2) < 0 := by linarith
      rw [launch_heights_const w k hm hu (u' := -(min r1 (1 / 4) / 2))
          ⟨by linarith, by linarith⟩ (Or.inl ⟨h, h'⟩),
        hht _ ⟨by linarith, by linarith⟩ h'.ne, if_pos h', if_pos h]
    · have h' : 0 < min r1 (1 / 4) / 2 := by linarith
      rw [launch_heights_const w k hm hu (u' := min r1 (1 / 4) / 2)
          ⟨by linarith, by linarith⟩ (Or.inr ⟨h, h'⟩),
        hht _ ⟨by linarith, by linarith⟩ h'.ne', if_neg h'.not_gt, if_neg h.not_gt]
  obtain ⟨E, hE⟩ : ∃ E : SphereMap, ∀ x, E x = x.elim pole (fun v => pt (G v)) :=
    ⟨_, fun _ => rfl⟩
  have hEpt : ∀ v, E (pt v) = pt (G v) := fun v => hE _
  have hloc : localCoord E = G := funext fun v => by
    show value (E (pt v)) = G v
    rw [hEpt]
    rfl
  have hrealq : ∀ x ∈ Icc N.outer.l N.outer.r, ∃ t ∈ Ioo (-ρ) ρ, q t = x ∧ G x = t := by
    intro x hx
    have h1 : pt (x : ℂ) ∈ closure (pt '' U) := by
      refine frontier_subset_closure ?_
      rw [hfr]
      exact Or.inr ⟨x, hx, rfl⟩
    rw [hclos] at h1
    obtain ⟨z, hz, h2⟩ := h1
    rw [hpt.injective h2] at hz
    obtain ⟨u, hu, hqu⟩ := hNq' hz
    rcases hu with hu | ⟨t, ht, rfl⟩
    · have h3 : 0 < (q u).im := hq.mapsH hu
      rw [hqu] at h3
      simp at h3
    · exact ⟨t, ht, hqu, by rw [← hqu]; exact hGq _ (hflat t ht)⟩
  have hwallE : ∀ x t : ℝ, G x = t → (value (E (realPt x))).re = t := by
    intro x t h
    show (value (E (pt (x : ℂ)))).re = t
    rw [hEpt, h]
    rfl
  have hmid : points N.middle.inside ⊆ U := by
    intro z hz
    have h1 : pt z ∈ onSphere N.outer.inside := hN.2.2.2.2.2.2.1 (mem_image_of_mem _ hz)
    rw [hON] at h1
    obtain ⟨z', hz', h2⟩ := h1
    exact hpt.injective h2 ▸ hz'
  refine ⟨⟨w, E, A⟩, hw, ?_, ?_, ?_, fun _ _ => rfl, ?_, ?_, ?_⟩
  · unfold Launch.valid
    dsimp only
    rw [hON, hclos]
    refine ⟨hready, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := hGq _ (hflat 0 ⟨neg_lt_zero.2 hρ, hρ⟩)
      rw [Complex.ofReal_zero, hq.zero] at h
      rw [hEpt, h]
    · rintro _ ⟨z, hz, rfl⟩
      have h : ContinuousWithinAt G (closure U) z := (hGc z (hNq' hz)).mono hNq'
      unfold ContinuousWithinAt
      rw [← hpt.isEmbedding.map_nhdsWithin_eq, tendsto_map'_iff,
        show E ∘ pt = pt ∘ G from funext hEpt, hEpt]
      exact (hpt.continuous.tendsto _).comp h
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
      rw [hEpt, hEpt] at h
      have h1 := hpt.injective h
      obtain ⟨u, hu, rfl⟩ := hNq' ha
      obtain ⟨v, hv, rfl⟩ := hNq' hb
      rw [hGq u hu, hGq v hv] at h1
      rw [h1]
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨u, hu, rfl⟩ := hUqH hz
      rw [hEpt, hGq u (Or.inl hu)]
      exact mem_image_of_mem _ hu
    · rintro ⟨_, ⟨z, hz, rfl⟩, h⟩
      rw [hEpt] at h
      exact OnePoint.coe_ne_infty _ h
    · show DifferentiableOn ℂ (localCoord E) (points N.outer.inside)
      rw [hloc, ← hU]
      exact fun z hz => (hder z hz).differentiableAt.differentiableWithinAt
    · show Lift (points N.outer.inside) (localCoord E) A
      rw [hloc, ← hU]
      exact ⟨hA.1.mono hUqH, fun z hz => by rw [(hder z hz).deriv]; exact hA.2 z (hUqH hz)⟩
    · intro x hx x' hx' h
      obtain ⟨t, ht, hqt, hGt⟩ := hrealq x hx
      obtain ⟨t', ht', hqt', hGt'⟩ := hrealq x' hx'
      show (value (E (realPt x))).re < (value (E (realPt x'))).re
      rw [hwallE x t hGt, hwallE x' t' hGt']
      by_contra hc
      have h1 := hq.mono.monotoneOn (htr t' ht') (htr t ht) (not_lt.1 hc)
      simp only [hqt, hqt', Complex.ofReal_re] at h1
      exact absurd h (not_lt.2 h1)
    · intro x hx
      obtain ⟨t, ht, hqt, hGt⟩ := hrealq x hx
      show E (realPt x) = realPt (value (E (realPt x))).re
      rw [hwallE x t hGt]
      show E (pt (x : ℂ)) = pt (t : ℂ)
      rw [hEpt, hGt]
  · intro x hx
    obtain ⟨t, ht, hqt, hGt⟩ := hrealq x (Ioo_subset_Icc_self hx)
    have htm : t ∈ Ioo (-(1 / 4) : ℝ) (1 / 4) :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h00 : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.2 hr, hr⟩
    have hx0 : (q t).re = x := by rw [hqt, Complex.ofReal_re]
    have hq0 : (q (0 : ℝ)).re = 0 := by rw [Complex.ofReal_zero, hq.zero, Complex.zero_re]
    have hneg : t < 0 → x < 0 := fun h => by
      have h1 := hq.mono (htr t ht) h00 h
      simp only [hx0, hq0] at h1
      exact h1
    have hpos : 0 < t → 0 < x := fun h => by
      have h1 := hq.mono h00 (htr t ht) h
      simp only [hx0, hq0] at h1
      exact h1
    have hzero : t = 0 → x = 0 := fun h => by rw [← hx0, h, hq0]
    have hxt : x = 0 ↔ t = 0 := by
      refine ⟨fun h => ?_, hzero⟩
      rcases lt_trichotomy t 0 with h1 | h1 | h1
      · exact absurd h (hneg h1).ne
      · exact h1
      · exact absurd h (hpos h1).ne'
    have hwb : baseLaunch.wall x = x := rfl
    have hwB : Launch.wall ⟨w, E, A⟩ x = t := hwallE x t hGt
    rw [hwb, hwB]
    refine ⟨?_, ⟨0, tendsto_const_nhds, ?_⟩, fun hxm => ?_⟩
    · show x ∈ Word.bare.marks ↔ t ∈ w.marks
      rw [launch_bare_marks, mem_singleton_iff, hxt]
      refine ⟨fun h => h ▸ mem_insert _ _, fun h => ?_⟩
      by_contra h0
      have h1 := hm t h h0
      have h2 : |t| < 1 / 4 := abs_lt.2 htm
      linarith
    · show Tendsto A (𝓝[points N.outer.inside] (x : ℂ)) (𝓝 0)
      rw [← hU, ← hqt]
      exact hAflat t ht
    · change x ∉ Word.bare.marks at hxm
      rw [launch_bare_marks, mem_singleton_iff] at hxm
      have ht0 : t ≠ 0 := fun h => hxm (hzero h)
      show Word.bare.heights k x = w.heights k t
      rw [launch_bare_heights, hheights t htm ht0]
      rcases ht0.lt_or_gt with h | h
      · rw [if_pos (hneg h), if_pos h]
      · rw [if_neg (hpos h).not_gt, if_neg h.not_gt]
  · intro z hz
    show F z = localCoord E z
    rw [hloc]
    exact hFG (hUqH (hmid hz))
  · rw [hON, hclos]
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨u, hu, rfl⟩ := hNq' hz
    refine ⟨hqim u hu, ?_⟩
    show Tendsto (fun w => pt (F w)) (𝓝[IGBlueprint.H] (q u)) (𝓝 (E (pt (q u))))
    rw [hEpt, hGq u hu]
    refine (hpt.continuous.tendsto _).comp ?_
    intro W hW
    rw [mem_map, mem_nhdsWithin_iff_eventually]
    filter_upwards [collar_near hq hρ hρr hu hW] with v hv hvH
    obtain ⟨w', hwW, hw', rfl⟩ := hv (le_of_lt (show 0 < v.im from hvH))
    have hwH : w' ∈ H := by
      rcases hw' with h | ⟨t, ht, rfl⟩
      · exact h
      · have h1 : 0 < (q t).im := hvH
        rw [(hq.real t (htr t ht)).1] at h1
        exact absurd h1 (lt_irrefl _)
    show F (q w') ∈ W
    rw [hFq w' hwH]
    exact hwW
  · intro w' hw' _
    show E (pt (q w')) = pt w'
    rw [hEpt, hGq w' hw']
  · refine ⟨(fun z : ℂ => z + (spot sw i : ℂ)) '' (G '' closure U),
      (hK.image_of_continuousOn (hGc.mono hNq')).image (by fun_prop), ?_, ?_⟩
    · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rcases hGmaps (hNq' hz) with h | ⟨t, ht, h⟩
      · refine Or.inl (show 0 < (G z + (spot sw i : ℂ)).im from ?_)
        rw [Complex.add_im, Complex.ofReal_im, add_zero]
        exact h
      · refine Or.inr ⟨t + spot sw i, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
        show ((t + spot sw i : ℝ) : ℂ) = G z + (spot sw i : ℂ)
        rw [← h, Complex.ofReal_add]
    · intro z hz
      show localCoord E z + (spot sw i : ℂ) ∈ _
      rw [hloc]
      exact mem_image_of_mem (fun z : ℂ => z + (spot sw i : ℂ))
        (mem_image_of_mem G (subset_closure (hmid hz)))

end IGBlueprint.Lib.N27_3
