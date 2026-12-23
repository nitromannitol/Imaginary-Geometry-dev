import IGBlueprint.Lib.N30_5FinMkFull
import IGBlueprint.Lib.N30_5FinMkCell
import IGBlueprint.Lib.N30_5FinMkCovB
import IGBlueprint.Lib.N30_2FinClose
import IGBlueprint.Lib.N30_2FinC1

/-!
# Node 30.5, `MarkedOn`: every test is normal given the record

`stage_zero`: schedules of seeds and fixed cuts are compact, so node 30.2 applies. `stage_succ`: one more free request, by the
events seed, complete ray, cut before the exit from a stage. `norAll_all`: every adapted run has the property `NorAll`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_5FinMk

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec
  IGBlueprint.Lib.N30_2Meas IGBlueprint.Lib.N30_3FinAdv IGBlueprint.Lib.N30_2FinG IGBlueprint.Lib.N30_5FinHel
  IGBlueprint.Lib.N30_5Fin LQGMetric

variable {n m : ℕ} {d : Survey n} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {r : SurveyRun d m Ω}

/-! ### Compact schedules -/

/-- Node 30.2 for every schedule adapted to the full records. -/
theorem marked_all (hs : d.samples P r.h r.γ) (ha : Schedule.adapted d.b.U d.z P r.γ r.s .all) (hc : r.compact P) :
    ∃ M, r.marked P M := by
  obtain ⟨Ω', _, P', r', Ψ, hstd, hΨ, hP', hs', ha', hc', he⟩ := N30_2FinA1.canonical d m P r hs ha hc
  have hR : N30_2Fin.ReadOff d m := N30_2Fin.readOff_of (N30_2Fin.one_request d) (N30_2FinE.observed_thin d) N30_2FinD.seeds_removable
    (N30_1Proof.n30_1_of_n28_2 IGBlueprint.n28_2) N30_2FinC1.plane_mean N30_2FinC2.plane_unique
  exact (N30_2FinA2.pull_back hs.1 hs.2.2.2.1 P P' r r' Ψ hΨ hP' he
    ⟨N30_2FinJ.marked_of d m P' r' hs' ha' hc' (hR P' r' hstd hs' ha' hc'),
      N30_2FinF.common_seed_of d m (N30_2Fin.one_request d) P' r' hs' ha' hc'⟩).1

/-- A test read in the plane. -/
def toC {U : Window} (φ : Test U) : TestC := ⟨φ, φ.contDiff, φ.hasCompactSupport, subset_univ _⟩

theorem gc_t {U W : Window} (hW : ZBAdmissible W) (t : ℝ) (φ : Test U) :
    greenCov (points W) (t • φ : Test U) (t • φ : Test U) = t ^ 2 * greenCov (points W) φ φ := by
  have h1 : greenCov (points W) (t • toC φ : TestC) (t • toC φ : TestC) = ‖rv W (t • toC φ)‖ ^ 2 :=
    (norm_rv_sq hW _).symm
  have h2 : greenCov (points W) (toC φ) (toC φ) = ‖rv W (toC φ)‖ ^ 2 := (norm_rv_sq hW _).symm
  have h3 : greenCov (points W) (t • φ : Test U) (t • φ : Test U) = ‖rv W (t • toC φ)‖ ^ 2 := h1
  have h4 : greenCov (points W) φ φ = ‖rv W (toC φ)‖ ^ 2 := h2
  rw [h3, h4, rv_smul hW, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

theorem norAll_marked (hs : d.samples P r.h r.γ) (ha : Schedule.adapted d.b.U d.z P r.γ r.s .all) {M : Ω → Fld d.b.U}
    (hM : r.marked P M) : NorAll P r := by
  intro φ
  have hP : IsProbabilityMeasure P := hs.2.2.2.2.1
  rcases seeds_or_positive ha with ⟨s₀, h0, hx⟩ | hpos
  · refine ⟨fun _ => 0, measurable_const, fun t => ?_⟩
    filter_upwards [hx] with x h1 h2
    obtain ⟨i, hi⟩ := h2.1
    rw [h1] at hi
    exact absurd (h0 i) hi
  · have hpos' : ∀ᵐ x ∂P, x ∈ r.positive := hpos
    have e1 : P.restrict r.positive = P := Measure.restrict_eq_self_of_ae_mem hpos'
    obtain ⟨-, -, -, -, c5, -, c7, -⟩ := hM
    rw [e1] at c5 c7
    obtain ⟨hR, f, hf, hfe⟩ := c5
    refine ⟨fun x => f (hR.mk _ x) φ, (N30_2Ker.measurable_eval_fld φ).comp (hf.comp
      (N30_2Ker.measurable_mk_readSigma hR)), fun t => ?_⟩
    have e2 : (fun y => cis (t * Ys r φ y)) = fun y => cis (r.field y (t • φ)) := funext fun y => by
      rw [map_smul]; rfl
    filter_upwards [c7.2.2 (t • φ), hfe, hR.ae_eq_mk, N30_5FinMkCov.ae_adm hs, hpos'] with x h1 h2 h3 h4 h5 _
    rw [e2, h1, ← h3, h2, map_smul]
    show charGaussian (t * M x φ) (greenCov (points (r.complement x)) (t • φ : Test d.b.U) (t • φ : Test d.b.U)) = _
    exact congrArg (charGaussian (t * M x φ)) (gc_t (h4 m (r.s x) h5) t φ)

theorem stage_zero {h : Ω → Fld d.b.U} {γ : Ω → Fin n → Ray} (hs : d.samples P h γ) : Stage P d m h γ 0 := by
  intro s ha hf
  have hc : SurveyRun.compact (d := d) (m := m) ⟨h, γ, s⟩ P := by
    refine ae_of_all _ fun x k => ?_
    obtain ⟨i, c, hc, hsx⟩ := hf k (Nat.zero_le _)
    have : (s x k).atCut = c x := by rw [hsx]
    show (s x k).atCut ≠ .full
    rw [this]
    rcases hc with hc | ⟨hi, l, hc⟩ <;> rw [hc x] <;> simp
  obtain ⟨M, hM⟩ := marked_all (r := ⟨h, γ, s⟩) hs ha hc
  exact norAll_marked (r := ⟨h, γ, s⟩) hs ha hM

/-! ### One more free request -/

omit [MeasurableSpace Ω] in
theorem nor_glue_c {ι : Type} [Countable ι] [Nonempty ι] {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {E : Set Ω} {Y V : Ω → ℝ} {A : ι → Set Ω}
    (hA : ∀ k, MeasurableSet[G] (A k)) (h : ∀ k, Nor P G (A k ∩ E) Y V) (hc : ∀ᵐ x ∂P, x ∈ E → ∃ k, x ∈ A k) :
    Nor P G E Y V := by
  obtain ⟨f, hf⟩ := exists_surjective_nat ι
  refine nor_glue (A := fun k => A (f k)) (fun k => hA _) (fun k => h _) (hc.mono fun x hx hE => ?_)
  obtain ⟨k, hk⟩ := hx hE
  obtain ⟨l, rfl⟩ := hf k
  exact ⟨l, hk⟩

/-- The cases of a request. -/
def Case (r : SurveyRun d m Ω) (j : Fin m) (φ : Test d.b.U) (x : Ω) :
    Fin n × Option (Option (ℕ × ℕ × ℕ)) → Prop
  | (i, none) => (r.s x j).label = i ∧ (r.s x j).atCut = .seed
  | (i, some none) => (r.s x j).label = i ∧ (r.s x j).atCut = .full
  | (i, some (some (l, M, Λ))) => (∃ σ, Tru r j i l (-(M : ℝ)) M x σ) ∧ Vs (tr r j i l (-(M : ℝ))) φ x ≤ Λ

/-- The three cases, each on an event of the record. -/
theorem case_nor [NeZero n] (hs : d.samples P r.h r.γ) (ha : Schedule.adapted d.b.U d.z P r.γ r.s .all) {j : Fin m}
    (hf : Fixed d.b.U d.z r.γ r.s (j.val + 1)) (hS : Stage P d m r.h r.γ j.val) (φ : Test d.b.U) :
    ∀ q : Fin n × Option (Option (ℕ × ℕ × ℕ)), ∃ A, MeasurableSet[readSigma P r.R] A ∧
      Nor P (readSigma P r.R) (A ∩ good r) (Ys r φ) (Vs r φ) ∧ ∀ᵐ x ∂P, x ∈ good r → Case r j φ x q → x ∈ A := by
  have hV : CutCov d := cutCov d
  have hR : AEMeasurable r.R P := N30_2Rec.aemeasurable_record_all ha
  have key : ∀ (i : Fin n) (S : Set RayCut), MeasurableSet S → ∃ A, MeasurableSet[readSigma P r.R] A ∧
      ∀ᵐ x ∂P, x ∈ A ↔ r.R x ∈ Lab j i S := by
    intro i S hS
    refine ⟨hR.mk _ ⁻¹' Lab j i S, N30_2Ker.measurable_mk_readSigma hR (measurableSet_Lab j i hS), ?_⟩
    filter_upwards [hR.ae_eq_mk] with x hx
    rw [mem_preimage, ← hx]
  rintro ⟨i, _ | _ | ⟨l, M, Λ⟩⟩
  · obtain ⟨A, h1, h2⟩ := key i {c | c = .seed} measurableSet_seed
    refine ⟨A, h1, nor_seed hs ha hf hS i (N30_2Ker.readSigma_le _ _ h1) h2 φ, ?_⟩
    filter_upwards [h2] with x h3 _ h4
    exact h3.2 ((mem_Lab r x j i {c | c = .seed}).2 h4)
  · obtain ⟨A, h1, h2⟩ := key i {c | c = .full} measurableSet_fullCut
    refine ⟨A, h1, nor_full hV hs ha hf hS i (N30_2Ker.readSigma_le _ _ h1) h2 φ, ?_⟩
    filter_upwards [h2] with x h3 _ h4
    exact h3.2 ((mem_Lab r x j i {c | c = .full}).2 h4)
  · obtain ⟨A, h1, h2, h3⟩ := nor_cut hV hs ha hf hS i l M Λ φ
    exact ⟨A, h1, h2, h3.mono fun x hx hg hc => hx hg hc.1 hc.2⟩

theorem case_ex (hs : d.samples P r.h r.γ) (ha : Schedule.adapted d.b.U d.z P r.γ r.s .all) (j : Fin m) (φ : Test d.b.U) :
    ∀ᵐ x ∂P, ∃ q, Case r j φ x q := by
  obtain ⟨hγ, hrg⟩ := N30_2FinG.ae_rays hs
  filter_upwards [hrg, (ha.2 j).1] with x h2 h3
  have h3' : (r.s x j).atCut.valid (around d.b.U (d.z (r.s x j).label)) (r.γ x (r.s x j).label) := h3
  cases hc : (r.s x j).atCut with
  | seed => exact ⟨((r.s x j).label, none), rfl, hc⟩
  | full => exact ⟨((r.s x j).label, some none), rfl, hc⟩
  | cut σ =>
    rw [hc] at h3'
    obtain ⟨l, hl⟩ := h3'
    have h5 : σ < et d.b.U d.z (r.γ x) (r.s x j).label (l + 1) :=
      lt_of_le_of_lt hl ((N28_2Fin.walks_of_rg (h2 (r.s x j).label)).strict l)
    obtain ⟨M, hM⟩ := exists_nat_gt |σ|
    obtain ⟨Λ, hΛ⟩ := exists_nat_ge (Vs (tr r j (r.s x j).label (l + 1) (-(M : ℝ))) φ x)
    exact ⟨((r.s x j).label, some (some (l + 1, M, Λ))),
      ⟨σ, rfl, hc, (abs_lt.1 hM).1.le, (abs_lt.1 hM).2, h5⟩, hΛ⟩

theorem norAll_step (hs : d.samples P r.h r.γ) (ha : Schedule.adapted d.b.U d.z P r.γ r.s .all) {j : Fin m}
    (hf : Fixed d.b.U d.z r.γ r.s (j.val + 1)) (hS : Stage P d m r.h r.γ j.val) : NorAll P r := by
  intro φ
  rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨i₀⟩⟩
  · refine ⟨fun _ => 0, measurable_const, fun t => ae_of_all _ fun x hx => ?_⟩
    obtain ⟨k, -⟩ := hx.1
    exact hn.elim (r.s x k).label
  have : NeZero n := ⟨fun h => by subst h; exact i₀.elim0⟩
  choose A hA hN hC using case_nor hs ha hf hS φ
  have : Nonempty (Fin n × Option (Option (ℕ × ℕ × ℕ))) := ⟨(i₀, none)⟩
  refine nor_glue_c hA hN ?_
  filter_upwards [ae_all_iff.2 hC, case_ex hs ha j φ] with x h1 ⟨q, hq⟩ h4
  exact ⟨q, h1 q h4 hq⟩

theorem stage_succ {h : Ω → Fld d.b.U} {γ : Ω → Fin n → Ray} (hs : d.samples P h γ) (j : Fin m)
    (hS : Stage P d m h γ j.val) : Stage P d m h γ (j.val + 1) :=
  fun s ha hf => norAll_step (r := ⟨h, γ, s⟩) hs ha hf hS

/-- **Every test is normal given the record of an adapted run.** -/
theorem norAll_all (hs : d.samples P r.h r.γ) (ha : Schedule.adapted d.b.U d.z P r.γ r.s .all) : NorAll P r := by
  have key : ∀ j ≤ m, Stage P d m r.h r.γ j := by
    intro j
    induction j with
    | zero => exact fun _ => stage_zero hs
    | succ j ih => exact fun hj => stage_succ hs ⟨j, hj⟩ (ih (Nat.le_of_succ_le hj))
  exact key m le_rfl r.s ha fun k hk => absurd k.isLt (not_lt.2 hk)

end IGBlueprint.Lib.N30_5FinMk
