import IGBlueprint.Lib.N14_4DeleteLast

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace IGBlueprint.Lib.N14_4

open IGBlueprint

/-- A conditional law for the last path given the initial tuple is also its
single-site resampling assertion, where the conditioning tuple has an erased
last entry. -/
theorem given_last_of_init {n : ℕ} {k : ℝ} {w : Word} {P : Measure (Fin (n+2) → Curve)}
    (h : Given P Fin.init (fun a => a (Fin.last (n+1)))
      (fun a => shoreLaw k w (a (Fin.last n)) (alongRay .right) false true)) :
    Given P (eraseAt (Fin.last (n+1))) (fun a => a (Fin.last (n+1)))
      (resample k w (Fin.last (n+1))) := by
  let A := fun a : Fin (n+1) → Curve => Fin.snoc (n := n+1) (α := fun _ => Curve) a (Curve.const (pt 0))
  let B : (Fin (n+2) → Curve) → Fin (n+1) → Curve := Fin.init
  have hA : Measurable A := (measurable_snoc (n+1)).comp (measurable_id.prodMk measurable_const)
  have hB : Measurable B := measurable_init (n+1)
  have hBA : ∀ a, B (A a) = a := fun a => Fin.init_snoc _ _
  have hE : A ∘ Fin.init = eraseAt (Fin.last (n+1)) := by
    funext a i
    cases i using Fin.lastCases with
    | last => simp [Function.comp_apply, A, eraseAt]
    | cast j => simp [Function.comp_apply, A, eraseAt, Fin.init, Function.update_of_ne (Fin.castSucc_ne_last j)]
  have hK : resample k w (Fin.last (n+1)) =
      (fun a : Fin (n+1) → Curve => shoreLaw k w (a (Fin.last n)) (alongRay .right) false true) ∘ B := by
    funext a
    have hp : 0 < n+1 := by omega
    simp [resample, hp, B, Fin.init]
    rfl
  rw [hK, ← hE]
  exact (given_comp_iff hA hB hBA).2 h

/-- Once the last pair has the bichord law inside the right pocket of the prefix,
its penultimate marginal yields the single-site outside-right conditional of
the shortened stack. The marginal conclusion of 14.1 is an explicit input. -/
theorem given_penultimate_of_prefix_bichord {n : ℕ} {k : ℝ} {w : Word}
    (hk : 0 < k) (hw : w.legal) {μ : Measure (Fin (n+3) → Curve)} [IsFiniteMeasure μ]
    (h : OrderedLaw k w μ)
    (hMarg : ∀ (v : Word), v.legal → ∀ U f, StripChart f U (pt 0) pole →
      ∀ ν, BichordIn f k v ν → ν.map Prod.fst = chordIn f k (v.more 0 2))
    (hPair : ∀ᵐ x ∂μ.map (prefixPaths n),
      let f := betweenChart (x (Fin.last n)) (alongRay .right)
      let v : Word := ⟨[], w.rechart f .right⟩
      let iL : Fin (n+3) := ⟨n+1, by omega⟩
      let iR : Fin (n+3) := ⟨n+2, by omega⟩
      BichordIn f k v ((condDistrib id (prefixPaths n) μ x).map (fun a => (a iL, a iR)))) :
    Given μ (prefixPaths n) (fun a => a ⟨n+1, by omega⟩)
      (fun x => shoreLaw k (⟨w.left, (0, 2) :: w.right⟩ : Word)
        (x (Fin.last n)) (alongRay .right) false true) := by
  let iL : Fin (n+3) := ⟨n+1, by omega⟩
  let iR : Fin (n+3) := ⟨n+2, by omega⟩
  let j : Fin (n+3) := ⟨n, by omega⟩
  apply given_of_ae_fiber_marginal (measurable_prefixPaths n) (measurable_pi_apply iL)
  filter_upwards [hPair, ae_prefix_fiber h] with x hx hfib
  obtain ⟨hfixed, hord, _⟩ := hfib
  let Q := condDistrib id (prefixPaths n) μ x
  obtain ⟨a, ha, hoa⟩ := (hfixed.and hord).exists
  have hpair := hoa j iL (show j.val < iL.val by change n < n+1; omega)
  have hval : a j = x (Fin.last n) := congrFun ha (Fin.last n)
  rw [hval] at hpair
  obtain ⟨U, -, hU, -, hbank⟩ := right_chart_of_orderedPair hpair
  let f := betweenChart (x (Fin.last n)) (alongRay .right)
  let v : Word := ⟨[], w.rechart f .right⟩
  have hl : v.legal := (legal_right_rechart hw hU hbank).1
  have hM := hMarg v hl U f hU _ hx
  change (Q.map (fun a => (a iL, a iR))).map Prod.fst = _ at hM
  have hobs : Measurable (fun a : Fin (n+3) → Curve => (a iL, a iR)) :=
    (measurable_pi_apply iL).prodMk (measurable_pi_apply iR)
  rw [Measure.map_map measurable_fst hobs] at hM
  have him := right_pocket_marginal_eq hk hw hU hbank
  change Q.map (fun a => a iL) = _
  rw [show Q.map (fun a => a iL) = chordIn f k (v.more 0 2) from hM, him]
  rfl

/-- Delete the last site whenever the penultimate conditional in the prefix
fiber has the bichord marginal. All other single-site laws follow from the
original ordered law by measurable coarsening. -/
theorem orderedLaw_init_of_penultimate {n : ℕ} {k : ℝ} {w : Word}
    {μ : Measure (Fin (n+3) → Curve)} (h : OrderedLaw k w μ)
    (hPen : Given μ (prefixPaths n) (fun a => a ⟨n+1, by omega⟩)
      (fun x => shoreLaw k (⟨w.left, (0, 2) :: w.right⟩ : Word)
        (x (Fin.last n)) (alongRay .right) false true)) :
    OrderedLaw k (⟨w.left, (0, 2) :: w.right⟩ : Word) (μ.map Fin.init) := by
  haveI := h.1
  have hprob : IsProbabilityMeasure (μ.map Fin.init) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_init (n+2)).aemeasurable).2 inferInstance
  refine ⟨hprob, ?_, fun i => ?_⟩
  · apply AeFactor.ae_map_of_ae (measurable_init (n+2))
    filter_upwards [h.2.1] with a ha
    intro i j hij
    exact ha i.castSucc j.castSucc hij
  · by_cases hi : i.val+1 < n+2
    · exact given_init_earlier h i hi
    · have he : i = Fin.last (n+1) := by
        apply Fin.ext
        have := i.isLt
        simp
        omega
      subst i
      have hG : Given (μ.map Fin.init) Fin.init (fun a => a (Fin.last (n+1)))
          (fun x => shoreLaw k (⟨w.left, (0, 2) :: w.right⟩ : Word)
            (x (Fin.last n)) (alongRay .right) false true) :=
        N14_1.given_map (measurable_init (n+2)) (measurable_init (n+1)) (measurable_pi_apply _) hPen
      exact given_last_of_init hG

end IGBlueprint.Lib.N14_4
