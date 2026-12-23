import IGBlueprint.Lib.N65_1FinArmRoo
import IGBlueprint.Lib.N65_3FinCvp
import IGBlueprint.Lib.N64_4FinNul
import IGBlueprint.Lib.N64_4FinFot
import IGBlueprint.Lib.N6_5FinLate
import IGBlueprint.Lib.N61_1After
import IGBlueprint.Lib.N47_4FinTls
import IGBlueprint.Lib.N77_3FinDen
import IGBlueprint.Lib.N63_3FinSkp

/-!
# Node 65.1, `ArmStep`: points which the images of the chords avoid

`Mis`: in a window where the chart is real, the image of the chord does not go through a fixed point `ξ`.
`Fst`: the image of the first point of the chord on a far part of the line is not in a fixed null set.
Both are proved for the chordal law and then for the chords of the arrival of a bank.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric Complex
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N65_1Fin.ArmS

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N62_7Fin (Slit)
open IGBlueprint.Lib.N64_4Fin (arr chd slit_ae)
open IGBlueprint.Lib.N49_2Fin (JR)
open IGBlueprint.Lib.N63_3Fin (nmap nrun nlyr nwrd)
open IGBlueprint.Lib.N63_6Fin (lyr)
open IGBlueprint.Lib.N65_3Fin (cond_pair turns_null nmap_aem yr yr_half yr_meas piece_aem)
open IGBlueprint.Lib.N6_5Fin (farBar isClosed_farBar)
open IGBlueprint.Lib.N62_6Fin (hdat)

/-! ### The chordal law -/

/-- In the window of centre `x₁` and radius `r/2` the image does not go through `ξ`. -/
def Mis (Ψ : SphereMap) (c : Curve) (ξ x₁ r M u v : ℝ) : Prop :=
  (∀ a : ℚ, |(a:ℝ) - x₁| < r → Ψ (realPt a) ∈ realPt '' Icc (-M) M) → (c.part u v).trace ⊆ pt '' hdat x₁ (r/2) → realPt ξ ∉ ((c.part u v).map Ψ).trace

variable {k : ℝ} {w : Word} {Ψ : SphereMap}

theorem avoid_ae (hk : flowing k) (hw : w.legal) {x : ℝ} (hx : x ≠ 0) : ∀ᵐ c ∂chordal k w, realPt x ∉ c.trace :=
  (ae_map_iff (PathMeasurable.aemeasurable_path hk.1 hw.1) (N15_3.measurableSet_mem_trace' _).compl).2 (N63_6Fin.ae_avoid hk hw hx)

theorem real_win (hc : ContinuousOn Ψ (closure half)) {x₁ r M : ℝ} (h : ∀ a : ℚ, |(a:ℝ) - x₁| < r → Ψ (realPt a) ∈ realPt '' Icc (-M) M) {y : ℝ} (hy : |y - x₁| < r) :
    ∃ y' : ℝ, Ψ (realPt y) = realPt y' := by
  have hcl : IsClosed (realPt '' Icc (-M) M) := (isCompact_Icc.image (OnePoint.continuous_coe.comp continuous_ofReal)).isClosed
  set O : Set ℝ := {y | |y - x₁| < r}
  have hO : IsOpen O := isOpen_lt (by fun_prop) continuous_const
  have h1 : y ∈ closure (O ∩ range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast.open_subset_closure_inter hO hy
  have h2 : ContinuousWithinAt (fun y : ℝ => Ψ (realPt y)) (O ∩ range ((↑) : ℚ → ℝ)) y :=
    (hc (realPt y) (N4_5.pt_mem_closure_half (by simp))).comp ((OnePoint.continuous_coe.comp continuous_ofReal).continuousWithinAt) fun y' _ => N4_5.pt_mem_closure_half (by simp)
  have h3 := h2.mem_closure h1 (t := realPt '' Icc (-M) M) (by rintro _ ⟨hyO, a, rfl⟩; exact h a hyO)
  rw [hcl.closure_eq] at h3
  obtain ⟨z, -, e⟩ := h3
  exact ⟨z, e.symm⟩

theorem mis_chord (hk : flowing k) (hw : w.legal) (hΨ : N63_1Fin.Inc Ψ) (ξ x₁ : ℝ) {r : ℝ} (hr0 : 0 < r) (M : ℝ) {u v : ℝ} (h0 : 0 < u) (h1 : u ≤ v) (h2 : v < 1) :
    ∀ᵐ c ∂chordal k w, Mis Ψ c ξ x₁ r M u v := by
  by_cases hP : ∀ a : ℚ, |(a:ℝ) - x₁| < r → Ψ (realPt a) ∈ realPt '' Icc (-M) M
  swap
  · exact Eventually.of_forall fun c h => absurd h hP
  have h3 := (ae_ball_iff ((fib_countable hΨ ξ).mono (sdiff_subset (t := {(0:ℝ)})))).2 fun x hx => avoid_ae hk hw (x := x) hx.2
  filter_upwards [h3, N5_3Fin.legal_good (show ordinary k from ⟨hk.1, hk.2.le⟩) hw] with c h4 hg _ htr hm
  have ht : (c.part u v).trace = c.run '' Icc u v := N15_1.trace_part _ h0.le h1 h2.le
  have hcu : (c.part u v).trace ⊆ closure half := fun p hp => by
    obtain ⟨z, hz, rfl⟩ := htr hp; exact N4_5.pt_mem_closure_half hz.1
  rw [map_tr _ _ (hΨ.cont.mono hcu), ht] at hm
  obtain ⟨_, ⟨s, hs, rfl⟩, e⟩ := hm
  obtain ⟨z, hz, ez⟩ := htr (by rw [ht]; exact ⟨s, hs, rfl⟩)
  have hz0 : z.im = 0 := by
    by_contra hne
    obtain ⟨w', hw', e2⟩ := hΨ.up ⟨z, lt_of_le_of_ne hz.1 (Ne.symm hne), rfl⟩
    have e4 : w' = (ξ:ℂ) := OnePoint.coe_injective (e2.trans ((congrArg Ψ ez).trans e))
    have : 0 < w'.im := hw'
    rw [e4, ofReal_im] at this; exact lt_irrefl _ this
  have e5 : z = (z.re:ℂ) := Complex.ext rfl (by simpa using hz0)
  have ez' : c.run s = realPt z.re := by rw [← ez]; exact congrArg pt e5
  have hsI : s ∈ Icc (0:ℝ) 1 := ⟨h0.le.trans hs.1, hs.2.trans h2.le⟩
  have hx1 : |z.re - x₁| ≤ r/2 := by
    have := hz.2; rw [e5, ← ofReal_sub, norm_real] at this; exact this
  have hx0 : z.re ≠ 0 := fun h => by
    have h6 : c.run s = c.run 0 := by rw [ez', h]; exact hg.2.1.symm
    linarith [hg.1 hsI ⟨le_rfl, zero_le_one⟩ h6, hs.1]
  refine h4 z.re ⟨⟨⟨r/2, by linarith, fun y hy => real_win hΨ.cont hP ?_⟩, by rw [← ez']; exact e⟩, hx0⟩ (ez' ▸ ⟨s, hsI, rfl⟩)
  calc |y - x₁| = |(y - z.re) + (z.re - x₁)| := by congr 1; ring
      _ ≤ |y - z.re| + |z.re - x₁| := abs_add_le _ _
      _ < r := by linarith

theorem marks_count (w : Word) : w.marks.Countable := by
  have h : w.marks = (N61_1.markSet w : Set ℝ) := Set.ext fun _ => N61_1.mem_markSet.symm
  rw [h]; exact (N61_1.markSet w).countable_toSet

/-- The first point on the far part of the line is not in a fixed null set. -/
theorem fst_chord (hk : flowing k) (hw : w.legal) (q : Side) {y : ℝ} (hy : 0 < y) {M : Set ℝ} (hM : volume M = 0) :
    ∀ᵐ c ∂chordal k w, c.run (c.firstTime (farBar q y)) = pole ∨ ∃ x : ℝ, c.run (c.firstTime (farBar q y)) = realPt x ∧ x ∉ M := by
  have hs : q.sign * q.sign = 1 := by cases q <;> norm_num [Side.sign]
  have hs0 : q.sign ≠ 0 := by cases q <;> norm_num [Side.sign]
  filter_upwards [N61_1.ae_jump_null hk.1 hw M hM, avoid_ae hk hw (mul_ne_zero hs0 hy.ne'),
    (ae_ball_iff ((marks_count w).mono (sdiff_subset (t := {(0:ℝ)})))).2 fun x hx => avoid_ae hk hw (x := x) hx.2,
    N5_3Fin.legal_good (show ordinary k from ⟨hk.1, hk.2.le⟩) hw] with c h1 h2 h3 hg
  have h01 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hfin : c.run 1 = pole := hg.2.2.1
  obtain ⟨a1, a2, -, a4⟩ := N47_4Fin.run_firstTime_mem (isClosed_farBar q y) h01 (show c.run 1 ∈ farBar q y by rw [hfin]; exact mem_insert _ _)
  set t := c.firstTime (farBar q y) with ht
  rcases a1 with a1 | ⟨r, hr, a1⟩
  · exact .inl a1
  right
  obtain ⟨x, hxr⟩ : ∃ x, q.sign * r = x := ⟨_, rfl⟩
  have hx : c.run t = realPt x := by rw [← a1, ← hxr]
  refine ⟨x, hx, ?_⟩
  have hr : y ≤ r := hr
  have hr' : y < r := lt_of_le_of_ne hr fun h => h2 ⟨t, a2, by rw [hx, ← hxr, h]⟩
  have hqx : q.sign * x = r := by rw [← hxr, ← mul_assoc, hs, one_mul]
  have hx0 : x ≠ 0 := fun h => by rw [h, mul_zero] at hqx; linarith
  have ht0 : 0 < t := lt_of_le_of_ne a2.1 fun h => hx0 (N43_3Fin.realPt_injective (by rw [← hx, ← h]; exact hg.2.1))
  refine h1 q t x ⟨⟨ht0, a2.2⟩, hx, ?_, y, by rw [hqx]; exact hr', ?_⟩ fun hm => h3 x ⟨hm, hx0⟩ ⟨t, a2, hx⟩
  · show 0 < q.sign * x; rw [hqx]; linarith
  · rintro z ⟨s, hs1, e⟩
    by_contra hz
    exact absurd (a4 s ⟨hs1.1, hs1.2.le.trans a2.2⟩ (.inr ⟨q.sign * z, (not_le.1 hz).le, by
      show realPt (q.sign * (q.sign * z)) = _; rw [← mul_assoc, hs, one_mul, e]⟩)) (not_le.2 hs1.2)

/-! ### The chords of the arrival -/

variable {K : ℝ} {s t : Side}

theorem nmap_null {a : Arrival} (S : Slit a.stem a.z a.x a.port a.seam) (j : ℕ) {N : Set ℝ} (hN : volume N = 0) :
    volume {x : ℝ | ∃ y ∈ N, nmap a j (realPt x) = realPt y} = 0 := by
  have h := S.hydro.1
  have T := N63_3Fin.nin_turn S j
  refine N64_4Fin.chart_null ⟨⟨N1_2.isRegion_half, h.1.2.1, h.1.2.2.1.comp ⟨T.maps, T.inj.injOn, T.image.ge⟩, (N63_3Fin.nmap_cont S j).mono subset_closure, fun z hz _ => ?_⟩,
    N63_3Fin.nmap_cont S j⟩ ?_ hN
  · obtain ⟨z', hz', e⟩ := hz
    have : z' = z := OnePoint.coe_injective e
    exact (N63_3Fin.nlyr_rdg S j).hol.differentiableAt (QuantumZipper.isOpen_H.mem_nhds (this ▸ hz'))
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨w, hw.1, rfl⟩

/-- **A property of the chordal law holds for the chords of the arrival.** -/
theorem chord_JR (h63 : N63_7Fin.Goal) (hK : narrow K) (s t : Side) (j : ℕ) {E : Set HField} (hE : NullMeasurableSet E (JR K s)) {Q : Arrival → Curve → Prop}
    (hQ : ∀ a a' c, SameRecord.sameSetting a a' → Q a' c → Q a c)
    (hdet : ∀ᵐ g ∂JR K s, j ≤ (arr K s t g).turns → Q (arr K s t g) (nrun (arr K s t g) j) → g ∈ E)
    (hlaw : ∀ g, let a := arr K s t g; Slit a.stem a.z a.x a.port a.seam → (nwrd a j).legal → ∀ᵐ c ∂chordal (dual K) (nwrd a j), Q a c) :
    ∀ᵐ g ∂JR K s, j ≤ (arr K s t g).turns → g ∈ E := by
  have hk : flowing (dual K) := N56_9Fin.flowing_dual hK.1
  refine cond_pair h63 hK s t j hE (R := fun a x => Q a (x.1.map a.chosen.toRight)) (fun a a' x h hh' => ?_) (hdet.mono fun g hg hj hR => hg hj hR) ?_
  · show Q a _; rw [SameRecord.chosen_eq h]; exact hQ a a' _ h hh'
  · intro g a S hj hleg
    have h5 : (nwrd a j).legal := by
      unfold nwrd; cases a.chosen
      · exact N19_1Cor.legal_swap hleg
      · exact hleg
    have h6 := hlaw g S h5
    change ∀ᵐ c ∂chordal (dual K) (nwrd a j), Q a c at h6
    rw [← N15_6.paired_fst hk.1 h5.1] at h6
    have h7 := ae_of_ae_map measurable_fst.aemeasurable h6
    revert h7
    unfold nwrd
    cases a.chosen with
    | right =>
      intro h7
      refine h7.mono fun x hx => ?_
      rw [show Side.right.toRight = id from rfl, N1_1.map_id]; exact hx
    | left =>
      intro h7
      rw [show Side.left.select (a.word j).swap (a.word j) = (a.word j).swap from rfl, ← N62_6Fin.paired_mir hk.1 hleg.1] at h7
      exact ae_of_ae_map N62_6Fin.meas_twin.aemeasurable h7

/-- The pieces of the images are measurable. -/
theorem yr_piece (h63 : N63_7Fin.Goal) (hK : narrow K) (s t : Side) (j : ℕ) {a b : ℝ} (h1 : 0 ≤ a) (h2 : a ≤ b) (h3 : b ≤ 1) :
    AEMeasurable (fun g => ((yr (arr K s t g) j).part a b).map (nmap (arr K s t g) j)) (JR K s) :=
  piece_aem (yr_meas h63 hK s t j) ((slit_ae h63 hK s t).mono fun _ hg => N63_3Fin.nmap_cont hg j) (fun _ hp => nmap_aem h63 hK s t j hp)
    ((yr_half h63 hK s t).mono fun _ hg => hg j) h1 h2 h3

/-- The event `Mis` is measurable. -/
theorem mis_null {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {Ψ : Ω → SphereMap} {c : Ω → Curve} {ξ : Ω → ℝ} {x₁ r M u v : ℝ}
    (hΨ : ∀ z ∈ closure half, AEMeasurable (fun ω => Ψ ω z) P) (hc : AEMeasurable c P) (hZ : AEMeasurable (fun ω => ((c ω).part u v).map (Ψ ω)) P)
    (hξ : AEMeasurable ξ P) : NullMeasurableSet {ω | Mis (Ψ ω) (c ω) (ξ ω) x₁ r M u v} P := by
  have hcl : IsClosed (realPt '' Icc (-M) M) := (isCompact_Icc.image (OnePoint.continuous_coe.comp continuous_ofReal)).isClosed
  have a1 : NullMeasurableSet {ω | ∀ a : ℚ, |(a:ℝ) - x₁| < r → Ψ ω (realPt a) ∈ realPt '' Icc (-M) M} P := by
    have e : {ω | ∀ a : ℚ, |(a:ℝ) - x₁| < r → Ψ ω (realPt a) ∈ realPt '' Icc (-M) M} = ⋂ a : ℚ, {ω | |(a:ℝ) - x₁| < r → Ψ ω (realPt a) ∈ realPt '' Icc (-M) M} := by ext ω; simp
    rw [e]
    refine NullMeasurableSet.iInter fun a => ?_
    by_cases ha : |(a:ℝ) - x₁| < r
    · simp only [ha, true_imp_iff]
      exact (hΨ _ (N4_5.pt_mem_closure_half (by simp))).nullMeasurableSet_preimage hcl.measurableSet
    · simp only [ha, false_imp_iff]; exact MeasurableSet.univ.nullMeasurableSet
  have a2 : NullMeasurableSet {ω | ((c ω).part u v).trace ⊆ pt '' hdat x₁ (r/2)} P := by
    have h0 : Measurable fun c : Curve => c.part u v := by
      have h1 : Measurable fun c : Curve => (c, u, v) := measurable_id.prodMk measurable_const
      exact CurveMeas.measurable_part.comp h1
    exact (h0.comp_aemeasurable hc).nullMeasurableSet_preimage (in_meas x₁ (r/2))
  have a3 : NullMeasurableSet {ω | realPt (ξ ω) ∈ (((c ω).part u v).map (Ψ ω)).trace} P :=
    (((OnePoint.continuous_coe.measurable.comp Complex.measurable_ofReal).comp_aemeasurable hξ).prodMk hZ).nullMeasurableSet_preimage N10_9Fin.measurableSet_on
  have e : {ω | Mis (Ψ ω) (c ω) (ξ ω) x₁ r M u v} = {ω | ∀ a : ℚ, |(a:ℝ) - x₁| < r → Ψ ω (realPt a) ∈ realPt '' Icc (-M) M}ᶜ ∪
      ({ω | ((c ω).part u v).trace ⊆ pt '' hdat x₁ (r/2)}ᶜ ∪ {ω | realPt (ξ ω) ∈ (((c ω).part u v).map (Ψ ω)).trace}ᶜ) := by
    ext ω; simp only [Mis, mem_ofPred_eq, mem_union, mem_compl_iff]; tauto
  rw [e]; exact a1.compl.union (a2.compl.union a3.compl)

theorem mis_JR (h63 : N63_7Fin.Goal) (hK : narrow K) (s t : Side) (j : ℕ) (ξ x₁ : ℝ) {r : ℝ} (hr : 0 < r) (M : ℝ) {u v : ℝ} (h0 : 0 < u) (h1 : u ≤ v) (h2 : v < 1) :
    ∀ᵐ g ∂JR K s, Mis (nmap (arr K s t g) j) (yr (arr K s t g) j) ξ x₁ r M u v := by
  have hk : flowing (dual K) := N56_9Fin.flowing_dual hK.1
  have hprob : IsProbabilityMeasure (JR K s) := N7_1F.isProb_word K (s.rootWord K)
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have key := chord_JR h63 hK s t j (mis_null (P := JR K s) (Ψ := fun g => nmap (arr K s t g) j) (c := fun g => yr (arr K s t g) j) (ξ := fun _ => ξ) (x₁ := x₁) (r := r) (M := M)
      (u := u) (v := v) (fun z hz => nmap_aem h63 hK s t j hz) (yr_meas h63 hK s t j) (yr_piece h63 hK s t j h0.le h1 h2.le) aemeasurable_const)
    (Q := fun a c => Mis (nmap a j) c ξ x₁ r M u v) (fun a a' c h hh => by rw [N63_3Fin.nmap_same h j]; exact hh)
    (Eventually.of_forall fun g hj hQ => by
      show Mis _ (yr (arr K s t g) j) _ _ _ _ _ _
      rw [show yr (arr K s t g) j = nrun (arr K s t g) j from ite_eq_left hj]; exact hQ)
    (fun g S hleg => mis_chord hk hleg (nmap_inc S j) ξ x₁ hr M h0 h1 h2)
  refine key.mono fun g hg => ?_
  by_cases hj : j ≤ (arr K s t g).turns
  · exact hg hj
  · intro _ htr
    exfalso
    rw [show yr (arr K s t g) j = Curve.const pole from ite_eq_right hj, N15_1.trace_part _ h0.le h1 h2.le] at htr
    obtain ⟨z, -, hz⟩ := htr ⟨u, ⟨le_rfl, h1⟩, rfl⟩
    have h4 : (Curve.const pole).run u = pole := by
      have : (Curve.const pole).run u ∈ (Curve.const pole).trace := ⟨u, ⟨h0.le, h1.trans h2.le⟩, rfl⟩
      rwa [N40_4Fin.const_trace] at this
    rw [h4] at hz; exact OnePoint.coe_ne_infty z hz

/-- The image of the first point of the chord on a far part of the line. -/
def Fst (Ψ : SphereMap) (c : Curve) (q : Side) (y : ℝ) : Sph := Ψ (c.run (c.firstTime (farBar q y)))

theorem fst_aem (h63 : N63_7Fin.Goal) (hK : narrow K) (s t : Side) (j : ℕ) (q : Side) (y : ℝ) :
    AEMeasurable (fun g => Fst (nmap (arr K s t g) j) (yr (arr K s t g) j) q y) (JR K s) := by
  have hprob : IsProbabilityMeasure (JR K s) := N7_1F.isProb_word K (s.rootWord K)
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hsub : ∀ c : Curve, (c.through (farBar q y)).trace ⊆ c.trace := fun c => by
    have h := N4_1.firstTime_mem c (farBar q y)
    rw [show c.through (farBar q y) = c.part 0 (c.firstTime (farBar q y)) from rfl, N15_1.trace_part _ le_rfl h.1 h.2]
    rintro _ ⟨r, hr, rfl⟩; exact ⟨r, ⟨hr.1, hr.2.trans h.2⟩, rfl⟩
  have h1 : AEMeasurable (fun g => ((yr (arr K s t g) j).through (farBar q y)).map (nmap (arr K s t g) j)) (JR K s) :=
    N42_1Fin.aemeasurable_mapCurve ((slit_ae h63 hK s t).mono fun _ hg => N63_3Fin.nmap_cont hg j) (fun _ hp => nmap_aem h63 hK s t j hp)
      ((N37_3.measurable_through (isClosed_farBar q y)).comp_aemeasurable (yr_meas h63 hK s t j)) ((yr_half h63 hK s t).mono fun _ hg => (hsub _).trans (hg j))
  refine ((N1_1.measurable_run 1).comp_aemeasurable h1).congr ?_
  filter_upwards [slit_ae h63 hK s t, yr_half h63 hK s t] with g S hg
  refine (N7_4Fin.map_facts' ((N63_3Fin.nmap_cont S j).mono ((hsub _).trans (hg j)))).2.1.trans ?_
  exact congrArg _ (N77_3Fin.Sup.through_fin _ _)

/-- **The image of the first point on a far part of the line avoids a null set.** -/
theorem fst_JR (h63 : N63_7Fin.Goal) (hK : narrow K) (s t : Side) (j : ℕ) (q : Side) {y : ℝ} (hy : 0 < y) {N : Set ℝ} (hN : volume N = 0) :
    ∀ᵐ g ∂JR K s, ∀ y' ∈ N, Fst (nmap (arr K s t g) j) (yr (arr K s t g) j) q y ≠ realPt y' := by
  have hk : flowing (dual K) := N56_9Fin.flowing_dual hK.1
  set N' := toMeasurable volume N
  have n1 : MeasurableSet N' := measurableSet_toMeasurable _ _
  have n2 : volume N' = 0 := by rw [measure_toMeasurable]; exact hN
  have hE : MeasurableSet (realPt '' N') :=
    ((OnePoint.continuous_coe.comp continuous_ofReal : Continuous realPt).measurableEmbedding N43_3Fin.realPt_injective).measurableSet_image.2 n1
  have key := chord_JR h63 hK s t j (E := {g | Fst (nmap (arr K s t g) j) (yr (arr K s t g) j) q y ∉ realPt '' N'})
    ((fst_aem h63 hK s t j q y).nullMeasurableSet_preimage hE.compl)
    (Q := fun a c => c.run (c.firstTime (farBar q y)) = pole ∨ ∃ x : ℝ, c.run (c.firstTime (farBar q y)) = realPt x ∧ x ∉ {x : ℝ | ∃ y ∈ N', nmap a j (realPt x) = realPt y})
    (fun a a' c h hh => by rw [N63_3Fin.nmap_same h j]; exact hh) ?_
    (fun g S hleg => fst_chord hk hleg q hy (nmap_null S j n2))
  · filter_upwards [key, slit_ae h63 hK s t] with g hg S y' hy' e
    by_cases hj : j ≤ (arr K s t g).turns
    · exact hg hj ⟨y', subset_toMeasurable _ _ hy', e.symm⟩
    · unfold Fst at e
      rw [show yr (arr K s t g) j = Curve.const pole from ite_eq_right hj] at e
      have h4 : (Curve.const pole).run ((Curve.const pole).firstTime (farBar q y)) = pole := by
        have : (Curve.const pole).run ((Curve.const pole).firstTime (farBar q y)) ∈ (Curve.const pole).trace := ⟨_, N4_1.firstTime_mem _ _, rfl⟩
        rwa [N40_4Fin.const_trace] at this
      rw [h4, N63_3Fin.nmap_pole S j, ite_eq_right (by omega)] at e
      exact (OnePoint.coe_ne_infty _ e.symm).elim
  · filter_upwards [slit_ae h63 hK s t, N64_4Fin.tip_ae h63 hK s t n2] with g S hx hj hQ
    show Fst _ (yr (arr K s t g) j) _ _ ∉ _
    rw [show yr (arr K s t g) j = nrun (arr K s t g) j from ite_eq_left hj]
    rintro ⟨y', hy', e⟩
    unfold Fst at e
    rcases hQ with h | ⟨x, h, hx'⟩
    · rw [h, N63_3Fin.nmap_pole S j] at e
      split_ifs at e
      · exact hx (N43_3Fin.realPt_injective e ▸ hy')
      · exact OnePoint.coe_ne_infty _ e
    · rw [h] at e; exact hx' ⟨y', hy', e.symm⟩

end IGBlueprint.Lib.N65_1Fin.ArmS
