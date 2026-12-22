import IGBlueprint.Lib.N27_1Q11Win
import IGBlueprint.Lib.N27_1Q8
import IGBlueprint.Lib.N26_1FinRecover
import IGBlueprint.Lib.N26_1FinBank
import IGBlueprint.Lib.N28_2FinFam

/-!
# Node 27.1, piece Q11: the model ray in the half-plane given the field on `A`

`seenA A x`: the field on `A` of a sample `x` of the model law. `mod_ac`: this field, moved to the seed, is absolutely
continuous in inner windows for the zero boundary field of `A` seen from `i`. `mod_level`: the conditional law of
the coded ray given this field, stopped at the exit from a window, is the kernel `rayKer`. `mod_set`: a Borel set of
codes of rays of an analytic set `S` which carries the outer probability of `S`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_1Q11

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N22_1Fin (RayPath rayCode rayDecode Adm Good)
open IGBlueprint.Lib.N25_1Fin (Rg mem_around cutRay)
open IGBlueprint.Lib.N24_3Fin (le_of_inside)
open IGBlueprint.Lib.N21_2Fin (GivenL)
open IGBlueprint.Lib.N27_1Q4 (rayKer)
open IGBlueprint.Lib.N28_2Fin (RayStd decR encR decR_encR measurable_decR measurable_encR measurable_moveField
  move_back_self move_forth moveField_law around_maps maps_around ae_good_maximal maximal_snd)

/-! ### The code of the stopped ray -/

/-- The code of the ray stopped at the exit from `W`, read from the code of the ray. -/
def stopC (V W : Window) (s : RayStd) : RayPath := rayCode (Ray.stop V W (decR s))

theorem measurable_stopC (V W : Window) : Measurable (stopC V W) := by
  have e : stopC V W = fun s : RayStd => rayCode (cutRay W (rayDecode (s (sInf {j | insideCompactly W (exhauster V j)})))) :=
    funext fun s => congrArg rayCode (N25_1Fin.cutRay_eq (N22_1Fin.rayDecode_good _)).symm
  rw [e]
  exact N22_1Fin.measurable_rayCode.comp ((N25_1Fin.measurable_cutRay W).comp
    (N22_1Fin.measurable_rayDecode.comp (measurable_pi_apply _)))

theorem stop_good (V W : Window) (s : RayStd) : Ray.stop V W (decR s) ∈ Good :=
  N22_1Fin.good_absolute (N22_1Fin.rayDecode_good _) _

/-- Two stopped rays with the same code are equal. -/
theorem code_inj {e e' : PlaneRay} (h : e ∈ Good) (h' : e' ∈ Good) (he : rayCode e = rayCode e') : e = e' := by
  rw [← N22_1Fin.rayDecode_rayCode h, he, N22_1Fin.rayDecode_rayCode h']

/-! ### The law of the model -/

section Model

variable {p : Seed} {A : Window} {c : ℝ}

theorem mem_half : Complex.I ∈ points hWin := by
  show (0 : ℝ) < Complex.I.im; simp

theorem data_half (c : ℝ) : properData (around hWin Complex.I) fun _ => c :=
  N25_6Fin.proper_around (m := fun _ => c) (fun _ _ => InnerProductSpace.harmonicAt_const c) mem_half

theorem laws_half (hp : p.good) (c : ℝ) : N25_1Fin.ExitLaws p (around hWin Complex.I) fun _ => c :=
  N25_1Fin.exitLaws_of N22_1Fin.n22_1_of hp (data_half c)

/-- The field of the half-plane. -/
def homeF (h : Fld (around hWin Complex.I)) : Fld hWin := moveField hWin (-Complex.I) 0 h

theorem measurable_homeF : Measurable homeF := measurable_moveField maps_around

theorem away_homeF (h : Fld (around hWin Complex.I)) :
    moveField (around hWin Complex.I) Complex.I 0 (homeF h) = h := by
  have := move_forth (z := Complex.I) (c := 0) h
  rwa [neg_zero] at this

/-- The field on `A` of a sample of the model. -/
def seenA (A : Window) (x : MaxPair (around hWin Complex.I)) : Fld A := restrictField A (homeF x.2)

theorem measurable_seenA (hA : A ≤ hWin) : Measurable (seenA A) :=
  (N2_3R.measurable_restrictField hA).comp (measurable_homeF.comp measurable_snd)

theorem law_homeF (hp : p.good) (c : ℝ) :
    (maximal p (around hWin Complex.I) fun _ => c).map (fun x => homeF x.2) = gffLaw hWin fun _ => c := by
  have h1 := moveField_law (z := Complex.I) (c := 0) (m := fun _ => c) N6_4Fin.greenian_hWin continuousOn_const
  simp only [add_zero] at h1
  have h2 := maximal_snd (laws_half hp c)
  have e : (maximal p (around hWin Complex.I) fun _ => c).map (fun x => homeF x.2) =
      ((maximal p (around hWin Complex.I) fun _ => c).map Prod.snd).map homeF := by
    rw [Measure.map_map measurable_homeF measurable_snd]; rfl
  rw [e, h2, ← h1, Measure.map_map measurable_homeF (measurable_moveField around_maps)]
  have e2 : homeF ∘ (moveField (around hWin Complex.I) Complex.I 0 : Fld hWin → _) = id := funext fun h => by
    have := move_back_self (z := Complex.I) (c := 0) h
    rwa [neg_zero] at this
  rw [e2, Measure.map_id]

theorem law_seenA (hp : p.good) (c : ℝ) (hA : A ≤ hWin) :
    (maximal p (around hWin Complex.I) fun _ => c).map (seenA A) =
      (gffLaw hWin fun _ => c).map (restrictField A) := by
  have h1 : Measurable fun x : MaxPair (around hWin Complex.I) => homeF x.2 := measurable_homeF.comp measurable_snd
  rw [← law_homeF hp c, Measure.map_map (N2_3R.measurable_restrictField hA) h1]
  rfl

theorem cut_seenA {O : Window} (hA : A ≤ hWin) (hO : ∀ w ∈ points O, w + Complex.I ∈ points A)
    (x : MaxPair (around hWin Complex.I)) :
    moveField O Complex.I 0 (seenA A x) = restrictField O x.2 := by
  have h1 := move_sub (c := 0) (fun w hw => mem_around.2 (hA (hO w hw))) hO hA (homeF x.2)
  rw [away_homeF] at h1
  exact h1.symm

/-- **The field on `A`, moved to the seed**, in an inner window. -/
theorem mod_ac (hp : p.good) (c : ℝ) (hA : A ≤ hWin) (hAI : Complex.I ∈ points A) {Q : Window}
    (hQ : insideCompactly Q (around A Complex.I)) :
    ((gffLaw hWin fun _ => c).map (restrictField A)).map (moveField Q Complex.I 0) ≪
      (gffLaw (around A Complex.I) fun _ => 0).map (restrictField Q) := by
  have hQA : ∀ w ∈ points Q, w + Complex.I ∈ points A := fun w hw => mem_around.1 (hQ.2 (subset_closure hw))
  have hAH : around A Complex.I ≤ around hWin Complex.I := fun w hw => mem_around.2 (hA (mem_around.1 hw))
  have hR : Measurable (restrictField Q : Fld (around hWin Complex.I) → Fld Q) :=
    N2_3R.measurable_restrictField ((le_of_inside hQ).trans hAH)
  have hD := data_half c
  rw [← law_seenA hp c hA, Measure.map_map (measurable_moveField hQA) (measurable_seenA hA)]
  have e : (moveField Q Complex.I 0 ∘ seenA A) = restrictField Q ∘ Prod.snd := funext fun x => cut_seenA hA hQA x
  rw [e, ← Measure.map_map hR measurable_snd, maximal_snd (laws_half hp c)]
  exact (N25_2.proper_equiv_ref hD.1.2 hD.2.2.2.2 hAH hQ.1 hQ.2
    ⟨0, mem_around.2 (by rwa [zero_add])⟩).1

/-- **The conditional law of the model ray given the field on `A`**, stopped at the exit from a window. -/
theorem mod_level (hp : p.good) (c : ℝ) (hA : A ≤ hWin) {Λ : Kernel (Fld A) RayStd} [IsMarkovKernel Λ]
    (hΛ : GivenL (maximal p (around hWin Complex.I) fun _ => c) (seenA A) (fun x => encR x.1) Λ) {W O : Window}
    (h0 : (0 : ℂ) ∈ points W) (hWc : IsConnected (points W)) (hWO : insideCompactly W O)
    (hO : insideCompactly O (around A Complex.I)) :
    ∀ᵐ v ∂(gffLaw hWin fun _ => c).map (restrictField A),
      (Λ v).map (stopC (around hWin Complex.I) W) = rayKer hp W O (moveField O Complex.I 0 v) := by
  have hE := laws_half hp c
  have hP : IsProbabilityMeasure (maximal p (around hWin Complex.I) fun _ => c) := hE.max.1
  have hOA : ∀ w ∈ points O, w + Complex.I ∈ points A := fun w hw => mem_around.1 (hO.2 (subset_closure hw))
  have hAH : around A Complex.I ≤ around hWin Complex.I := fun w hw => mem_around.2 (hA (mem_around.1 hw))
  have hOH : insideCompactly O (around hWin Complex.I) := ⟨hO.1, hO.2.trans hAH⟩
  have hR : Measurable (restrictField O : Fld (around hWin Complex.I) → Fld O) :=
    N2_3R.measurable_restrictField (le_of_inside hOH)
  have hM : Measurable (moveField O Complex.I 0 : Fld A → Fld O) := measurable_moveField hOA
  have hid : HasLawOn (maximal p (around hWin Complex.I) fun _ => c)
      (fun x : MaxPair (around hWin Complex.I) => (x.1, x.2)) (maximal p (around hWin Complex.I) fun _ => c) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have h1 := N27_1Q4.proper_given hp h0 hWc hWO (data_half c) hOH hid
  have h2 := N21_2Fin.givenL_of_given (K := (rayKer hp W O).comap (restrictField O) hR) h1
    (ae_of_all _ fun x => (Kernel.comap_apply _ _ _).symm)
  have h3 := h2.coarsen ((N2_3R.measurable_restrictField hA).comp measurable_homeF)
    (K' := (rayKer hp W O).comap (moveField O Complex.I 0) hM) (ae_of_all _ fun x => by
      rw [Kernel.comap_apply, Kernel.comap_apply]
      exact congrArg _ (cut_seenA hA hOA x).symm)
  have hs := measurable_stopC (around hWin Complex.I) W
  have h4 := hΛ.output (T := fun y => stopC (around hWin Complex.I) W y.2) (hs.comp measurable_snd)
    (K' := Λ.map (stopC (around hWin Complex.I) W)) (ae_of_all _ fun x => (Kernel.map_apply _ hs _).symm)
  have : IsMarkovKernel (Λ.map (stopC (around hWin Complex.I) W)) := Kernel.IsMarkovKernel.map _ hs
  have h5 := N27_5FinLR.givenL_unique (h4.congr Filter.EventuallyEq.rfl (by
    filter_upwards [ae_good_maximal hE] with x hx
    show rayCode (Ray.stop _ W (decR (encR x.1))) = rayCode (Ray.stop _ W x.1)
    rw [decR_encR hx])) h3
  rw [← law_seenA hp c hA]
  filter_upwards [h5] with v hv
  rw [Kernel.map_apply _ hs, Kernel.comap_apply] at hv
  exact hv

/-- The codes of regular rays carry the model law. -/
theorem mod_rg (hp : p.good) (c : ℝ) :
    ∀ᵐ s ∂(maximal p (around hWin Complex.I) fun _ => c).map (fun x => encR x.1),
      Rg p (around hWin Complex.I) (decR s) := by
  have hE := laws_half hp c
  have hP : IsProbabilityMeasure (maximal p (around hWin Complex.I) fun _ => c) := hE.max.1
  have hid : HasLawOn (maximal p (around hWin Complex.I) fun _ => c)
      (fun x : MaxPair (around hWin Complex.I) => (x.1, x.2)) (maximal p (around hWin Complex.I) fun _ => c) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  refine N22_1Fin.ae_map_of_ae' (measurable_encR.comp measurable_fst) (N26_1Fin.stdAe_max (ae_good_maximal hE))
    (N26_1Fin.stdAe_std _) ?_
  filter_upwards [ae_good_maximal hE, N25_1Fin.rg_proper hE (γ := Prod.fst) (X := Prod.snd) hid] with x x1 x2
  show Rg p _ (decR (encR x.1))
  rw [decR_encR x1]
  exact x2

/-- A ray whose decoded code is regular is the decoded one. -/
theorem decode_rg {V : Window} {g : Ray} (h : Rg p V (decR (encR g))) : decR (encR g) = g := by
  refine decR_encR fun n => ?_
  by_contra hn
  have h1 := h.adm n
  have e : decR (encR g) n = rayDecode default := by
    show rayDecode (rayCode (g n)) = _
    unfold rayCode
    rw [dite_eq_right hn]
  rw [e] at h1
  exact h1.leaves.1 (h.ex.1 n).1.1

theorem polish_std : PolishSpace RayStd := by
  have h1 : PolishSpace C(ℝ, ℝ) := LQGMetric.polishSpace_continuousMap _ _
  have h2 : PolishSpace C(ℝ, ℂ) := LQGMetric.polishSpace_continuousMap _ _
  infer_instance

/-- **A Borel set of codes of rays of `S`** which carries the outer probability of `S`. -/
theorem mod_set (hp : p.good) (c : ℝ) {S : Set Ray} (hS : AnalyticSet (encR '' S)) :
    ∃ T : Set RayStd, MeasurableSet T ∧
      (∀ s ∈ T, ∃ g ∈ S, decR s = g ∧ Rg p (around hWin Complex.I) g) ∧
      maximal p (around hWin Complex.I) (fun _ => c) {x | x.1 ∈ S} ≤
        ((maximal p (around hWin Complex.I) fun _ => c).map fun x => encR x.1) T := by
  have hE := laws_half hp c
  have hP : IsProbabilityMeasure (maximal p (around hWin Complex.I) fun _ => c) := hE.max.1
  have hm : Measurable fun x : MaxPair (around hWin Complex.I) => encR x.1 := measurable_encR.comp measurable_fst
  set ρ := (maximal p (around hWin Complex.I) fun _ => c).map fun x => encR x.1 with hρ
  have := polish_std
  obtain ⟨T₀, h1, h2, h3⟩ :=
    (InteractingSLE.analyticSet_nullMeasurableSet hS ρ).exists_measurable_subset_ae_eq
  set N := toMeasurable ρ {s | ¬ Rg p (around hWin Complex.I) (decR s)} with hN
  have hN0 : ρ N = 0 := by rw [hN, measure_toMeasurable]; exact ae_iff.1 (mod_rg hp c)
  refine ⟨T₀ \ N, h2.diff (measurableSet_toMeasurable _ _), fun s hs => ?_, ?_⟩
  · have h4 : Rg p (around hWin Complex.I) (decR s) := by
      by_contra h5; exact hs.2 (subset_toMeasurable _ _ h5)
    obtain ⟨g, hg, rfl⟩ := h1 hs.1
    have h5 := decode_rg h4
    exact ⟨g, hg, h5, h5 ▸ h4⟩
  · rw [measure_sdiff_null hN0, measure_congr h3]
    refine le_trans (measure_mono ?_) (Measure.le_map_apply hm.aemeasurable _)
    exact fun x hx => ⟨x.1, hx, rfl⟩

end Model

end IGBlueprint.Lib.N27_1Q11
