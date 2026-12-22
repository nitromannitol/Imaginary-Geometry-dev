import IGBlueprint.Lib.N9_4MirrorCouple
import IGBlueprint.Lib.N7_4PassCode
import IGBlueprint.Lib.N15_5LeftFree
import IGBlueprint.Lib.N7_4CurveTools
import IGBlueprint.Lib.N15_3Mirror
import InteractingSLE.Spec.Sec7.FlowReflectFlow

/-!
# Mirroring the coded pass operations

The reflection `z ↦ -conj z` commutes with every deterministic operation of one
coded pass step: chart images of curves, joins, straight connectors, the next
connector site, and the word of the new root.
-/

noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Real Classical ComplexConjugate

namespace IGBlueprint.Lib.N9_4Mirror

open IGBlueprint IGBlueprint.Lib InteractingSLE
open InteractingSLE.Sec7.FlowReflect
open PiecewiseConstantBoundaryData (jumpSet leftLim rightLim)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

/-! ### Chart codes and curves -/

theorem continuous_mirror : Continuous mirror := N1_1.iso_mirror.continuous

theorem mirror_closure_half : MapsTo mirror (closure half) (closure half) :=
  N15_5.mirror_half.closure continuous_mirror

/-- Conjugation of a chart code by the reflection. -/
def conjCode (F : C(N42_1ChartRead.K, Sph)) : C(N42_1ChartRead.K, Sph) :=
  ⟨fun z => mirror (F ⟨mirror z.1, mirror_closure_half z.2⟩),
    continuous_mirror.comp (F.continuous.comp
      ((continuous_mirror.comp continuous_subtype_val).subtype_mk _))⟩

theorem conjCode_apply (F : C(N42_1ChartRead.K, Sph)) (z : N42_1ChartRead.K) :
    conjCode F z = mirror (F ⟨mirror z.1, mirror_closure_half z.2⟩) := rfl

theorem conjCode_idCode : conjCode N7_4.idCode = N7_4.idCode := by
  ext z
  exact N1_1.mirror_mirror _

theorem ofRaw_map_mirror (p : RawCurve) :
    (Curve.ofRaw p).map mirror = Curve.ofRaw (N1_1.rawMap N1_1.iso_mirror p) := by
  rw [N1_1.map_eq_cmap N1_1.iso_mirror, N1_1.cmap_ofRaw]

theorem mapCurve_mirror (F : C(N42_1ChartRead.K, Sph)) (c : Curve) :
    N42_1RecordOperations.mapCurve (conjCode F) (c.map mirror) =
      (N42_1RecordOperations.mapCurve F c).map mirror := by
  have hK : IsCompact (closure half : Set Sph) := isClosed_closure.isCompact
  have htr : (c.map mirror).trace ⊆ closure half ↔ c.trace ⊆ closure half := by
    rw [N15_5.trace_mirror, image_subset_iff]
    refine ⟨fun h z hz => ?_, fun h z hz => mirror_closure_half (h hz)⟩
    have := mirror_closure_half (h hz)
    rwa [N1_1.mirror_mirror] at this
  by_cases hc : c.trace ⊆ closure half
  · have hc' := htr.2 hc
    set f : SphereMap := fun z => if h : z ∈ closure half then F ⟨z, h⟩ else pole with hfdef
    have hf : ContinuousOn f (closure half) := by
      rw [continuousOn_iff_continuous_restrict]
      refine F.continuous.congr fun z => ?_
      change F z = dite (z.1 ∈ closure half) (fun h => F ⟨z.1, h⟩) (fun _ => pole)
      rw [dif_pos z.2]
    have hfm : ContinuousOn (mirror ∘ f) (closure half) := continuous_mirror.comp_continuousOn hf
    have hf' : ContinuousOn (mirror ∘ f ∘ mirror) (closure half) :=
      continuous_mirror.comp_continuousOn
        (hf.comp continuous_mirror.continuousOn mirror_closure_half)
    have h1 : N42_1RecordOperations.mapCurve F c = c.map f := by
      rw [N17_2Chart.map_eq hK hc hf]
      unfold N42_1RecordOperations.mapCurve N4_6RandomMap.rawImage
      rw [dif_pos hc]
      congr 1
      ext u
      change F _ = dite (c.rep u ∈ closure half) (fun h => F ⟨c.rep u, h⟩) (fun _ => pole)
      rw [dif_pos (hc (N17_2Chart.rep_mem_trace c u))]
    have h2 : N42_1RecordOperations.mapCurve (conjCode F) (c.map mirror) =
        (c.map mirror).map (mirror ∘ f ∘ mirror) := by
      rw [N17_2Chart.map_eq hK hc' hf']
      unfold N42_1RecordOperations.mapCurve N4_6RandomMap.rawImage
      rw [dif_pos hc']
      congr 1
      ext u
      have hu := mirror_closure_half (hc' (N17_2Chart.rep_mem_trace (c.map mirror) u))
      refine congrArg mirror ?_
      change F _ = dite (mirror ((c.map mirror).rep u) ∈ closure half)
        (fun h => F ⟨mirror ((c.map mirror).rep u), h⟩) (fun _ => pole)
      rw [dif_pos hu]
    rw [h1, h2, N17_2Chart.map_map hK hK hc continuous_mirror.continuousOn mirror_closure_half hf',
      N17_2Chart.map_map hK isCompact_univ hc hf (mapsTo_univ _ _) continuous_mirror.continuousOn]
    congr 1
    funext z
    simp [Function.comp_apply, N1_1.mirror_mirror]
  · have hc' : ¬ (c.map mirror).trace ⊆ closure half := fun h => hc (htr.1 h)
    unfold N42_1RecordOperations.mapCurve N4_6RandomMap.rawImage
    rw [dif_neg hc, dif_neg hc', ofRaw_map_mirror]
    congr 1

theorem translateCode_mirror (x : ℝ) :
    conjCode (N42_1RecordOperations.translateCode x) =
      N42_1RecordOperations.translateCode (-x) := by
  ext z
  show mirror (translate (x : ℂ) (mirror z.1)) = translate ((-x : ℝ) : ℂ) z.1
  induction z.1 using OnePoint.rec with
  | infty => rfl
  | coe w =>
    show pt (-(star (-(star w) + (x : ℂ)))) = pt (w + ((-x : ℝ) : ℂ))
    congr 1
    apply Complex.ext <;> simp [add_comm]

theorem rawLine_mirror (x : ℝ) :
    Curve.ofRaw (N42_1RecordOperations.rawLine (-x)) =
      (Curve.ofRaw (N42_1RecordOperations.rawLine x)).map mirror := by
  rw [ofRaw_map_mirror]
  congr 1
  ext u
  show realPt ((u : ℝ) * -x) = mirror (realPt ((u : ℝ) * x))
  rw [N15_5.mirror_real, mul_neg]

theorem compCode_mirror {F G : C(N42_1ChartRead.K, Sph)} (hg : ∀ z, G z ∈ closure half) :
    N42_1RecordOperations.compCode (conjCode F, conjCode G) =
      conjCode (N42_1RecordOperations.compCode (F, G)) := by
  have hg' : ∀ z, conjCode G z ∈ closure half := fun z =>
    mirror_closure_half (hg _)
  ext z
  rw [N42_1RecordOperations.compCode_eq hg']
  change mirror (F ⟨mirror (mirror (G ⟨mirror z.1, mirror_closure_half z.2⟩)), _⟩) =
    mirror (N42_1RecordOperations.compCode (F, G) ⟨mirror z.1, mirror_closure_half z.2⟩)
  rw [N42_1RecordOperations.compCode_eq hg]
  congr 2
  apply Subtype.ext
  exact N1_1.mirror_mirror _

/-! ### Joins -/

theorem joinC_unmatched {a b : Curve} (h : a.finish ≠ b.start) : N1_1J.joinC (a, b) = a := by
  have h' : ¬ a.rep 1 = b.rep 0 := by
    rw [N7_1C.rep_one, N7_1C.rep_zero]
    exact h
  unfold N1_1J.joinC N1_1J.conc
  rw [dif_neg h']
  exact N17_2Chart.ofRaw_rep a

theorem joinC_mirror (a b : Curve) :
    N1_1J.joinC (a.map mirror, b.map mirror) = (N1_1J.joinC (a, b)).map mirror := by
  have hK : IsCompact (univ : Set Sph) := isCompact_univ
  have hs : (b.map mirror).start = mirror b.start :=
    N7_4.start_map_of_continuousOn hK (subset_univ _) continuous_mirror.continuousOn
  have hf : (a.map mirror).finish = mirror a.finish :=
    N7_4.finish_map_of_continuousOn hK (subset_univ _) continuous_mirror.continuousOn
  by_cases h : a.finish = b.start
  · have h' : (a.map mirror).finish = (b.map mirror).start := by rw [hf, hs, h]
    rw [N1_1J.joinC_eq_join h', N1_1J.joinC_eq_join h]
    exact (N7_4.map_join_eq hK (subset_univ _) (subset_univ _)
      continuous_mirror.continuousOn h).symm
  · have h' : (a.map mirror).finish ≠ (b.map mirror).start := fun e => by
      rw [hf, hs] at e
      have := congrArg mirror e
      rw [N1_1.mirror_mirror, N1_1.mirror_mirror] at this
      exact h this
    rw [joinC_unmatched h', joinC_unmatched h]

/-! ### The next connector site -/

theorem atSide_swap (w : Word) (s : Side) :
    w.swap.atSide s.opp = (w.atSide s).map (fun p => (-p.1, p.2)) := by
  cases s <;> rfl

theorem forwardDist_swap (s : Side) (w : Word) :
    N7_4.forwardDist s.opp w.swap = N7_4.forwardDist s w := by
  unfold N7_4.forwardDist
  refine iInf_congr fun i => ?_
  have e : (w.swap.atSide s.opp).getD i (0, 0) =
      (-((w.atSide s).getD i (0, 0)).1, ((w.atSide s).getD i (0, 0)).2) := by
    rw [atSide_swap]
    have h0 : ((0 : ℝ), (0 : ℝ)) = (fun p : ℝ × ℝ => (-p.1, p.2)) (0, 0) := by simp
    conv_lhs => rw [h0]
    exact List.getD_map _ _ _
  have hs : s.opp.sign = -s.sign := by cases s <;> simp [Side.opp, Side.sign]
  rw [e, hs]
  dsimp only
  rw [neg_mul_neg, abs_neg]

theorem opp_sign (s : Side) : s.opp.sign = -s.sign := by
  cases s <;> simp [Side.opp, Side.sign]

/-! ### The word at the new root -/

theorem fbd_cast (κ : ℝ) {n m n' m' : ℕ} (h1 : n = n') (h2 : m = m') (ρL xL : Fin n' → ℝ)
    (ρR xR : Fin m' → ℝ) (x : ℝ) :
    forceBoundaryData κ (fun i : Fin n => ρL (Fin.cast h1 i)) (fun i : Fin m => ρR (Fin.cast h2 i))
        (fun i : Fin n => xL (Fin.cast h1 i)) (fun i : Fin m => xR (Fin.cast h2 i)) x =
      forceBoundaryData κ ρL ρR xL xR x := by
  subst h1 h2
  rfl

theorem heights_swap (w : Word) (k : ℝ) {y : ℝ} (hy : -y ∉ N7_1H.marksF w) :
    w.swap.heights k y = reflData (w.heights k) y := by
  have hy' : -y ∉ forceJumpSet w.xL w.xR := by
    change -y ∉ w.marks
    rw [← N7_1H.coe_marksF]
    exact hy
  have h1 : w.swap.left.length = w.right.length := List.length_map _
  have h2 : w.swap.right.length = w.left.length := List.length_map _
  have eρL : w.swap.ρL = fun i => w.ρR (Fin.cast h1 i) := by
    funext i
    change ((w.right.map fun p => (-p.1, p.2))[i.val]'(by simpa using h1 ▸ i.isLt)).2 =
      (w.right[i.val]'(h1 ▸ i.isLt)).2
    rw [List.getElem_map]
  have eρR : w.swap.ρR = fun i => w.ρL (Fin.cast h2 i) := by
    funext i
    change ((w.left.map fun p => (-p.1, p.2))[i.val]'(by simpa using h2 ▸ i.isLt)).2 =
      (w.left[i.val]'(h2 ▸ i.isLt)).2
    rw [List.getElem_map]
  have exL : w.swap.xL = fun i => -w.xR (Fin.cast h1 i) := by
    funext i
    change ((w.right.map fun p => (-p.1, p.2))[i.val]'(by simpa using h1 ▸ i.isLt)).1 =
      -(w.right[i.val]'(h1 ▸ i.isLt)).1
    rw [List.getElem_map]
  have exR : w.swap.xR = fun i => -w.xL (Fin.cast h2 i) := by
    funext i
    change ((w.left.map fun p => (-p.1, p.2))[i.val]'(by simpa using h2 ▸ i.isLt)).1 =
      -(w.left[i.val]'(h2 ▸ i.isLt)).1
    rw [List.getElem_map]
  have h := forceBoundaryData_reflect k w.ρL w.ρR w.xL w.xR hy'
  rw [neg_neg] at h
  unfold Word.heights reflData
  rw [eρL, eρR, exL, exR]
  exact (fbd_cast k h1 h2 w.ρR (fun i => -w.xR i) w.ρL (fun i => -w.xL i) y).trans h

theorem marksF_swap (w : Word) : N7_1H.marksF w.swap = reflJumps (N7_1H.marksF w) := by
  ext y
  rw [mem_reflJumps, ← Finset.mem_coe, ← Finset.mem_coe, N7_1H.coe_marksF, N7_1H.coe_marksF]
  have e : w.swap.swap = w := by
    cases w
    simp [Word.swap, List.map_map, Function.comp_def]
  refine ⟨N15_3.marks_swap, fun h => ?_⟩
  have h2 := N15_3.marks_swap (w := w.swap) (y := -y) (by rwa [e])
  rwa [neg_neg] at h2

/-- The boundary word written through the jump set and the one-sided limits only. -/
private def wordOf (S : Finset ℝ) (L R : ℝ → ℝ) (k x θ : ℝ) : Word :=
  ⟨List.ofFn fun i : Fin ((S.filter (· < x)).card + 1) =>
    ((Fin.cons 0 (fun i => (S.filter (· < x)).orderEmbOfFin rfl (Fin.rev i) - x) :
        Fin ((S.filter (· < x)).card + 1) → ℝ) i,
      (Fin.cons (-(L x + θ * QuantumZipper.chiC k) / InteractingSLE.sleLambda k - 1)
        (fun i =>
          let y := (S.filter (· < x)).orderEmbOfFin rfl (Fin.rev i)
          (R y - L y) / InteractingSLE.sleLambda k) :
        Fin ((S.filter (· < x)).card + 1) → ℝ) i),
   List.ofFn fun i : Fin ((S.filter (x < ·)).card + 1) =>
    ((Fin.cons 0 (fun i => (S.filter (x < ·)).orderEmbOfFin rfl i - x) :
        Fin ((S.filter (x < ·)).card + 1) → ℝ) i,
      (Fin.cons ((R x + θ * QuantumZipper.chiC k) / InteractingSLE.sleLambda k - 1)
        (fun i =>
          let y := (S.filter (x < ·)).orderEmbOfFin rfl i
          (R y - L y) / InteractingSLE.sleLambda k) :
        Fin ((S.filter (x < ·)).card + 1) → ℝ) i)⟩

theorem word_congr {b b' : ℝ → ℝ} {J : Finset ℝ} (h : ∀ y ∉ J, b' y = b y) (k x θ : ℝ) :
    Steps.word ⟨b', J⟩ k x θ = Steps.word ⟨b, J⟩ k x θ := by
  have e : ∀ c : ℝ → ℝ, Steps.word ⟨c, J⟩ k x θ =
      wordOf (PiecewiseConstantBoundaryData.jumpSet c J) (PiecewiseConstantBoundaryData.leftLim c)
        (PiecewiseConstantBoundaryData.rightLim c) k x θ := fun _ => rfl
  rw [e, e, Restart.leftLim_congr h, Restart.rightLim_congr h, Restart.jumpSet_congr h]

theorem word_reflData {b : ℝ → ℝ} {J : Finset ℝ} (hb : IsPiecewiseConstantBoundaryData b J)
    (k x : ℝ) :
    Steps.word ⟨reflData b, reflJumps J⟩ k (-x) 0 = (Steps.word ⟨b, J⟩ k x 0).swap := by
  have eL := flowLineNL_reflData hb x
  have eR := flowLineNR_reflData hb x
  unfold Steps.word Word.swap
  simp only [List.map_ofFn]
  congr 1
  · rw [List.ofFn_congr eL]
    congr 1
    funext i
    have h1 := flowLineXL_reflData_apply b J hb x (Fin.cast eL.symm i)
    have h2 := flowLineRhoL_reflData_apply b J hb k x 0 (Fin.cast eL.symm i)
    rw [neg_zero] at h2
    simp only [Function.comp_apply, Prod.mk.injEq]
    exact ⟨h1, h2⟩
  · rw [List.ofFn_congr eR]
    congr 1
    funext i
    have h1 := flowLineXR_reflData_apply b J hb x (Fin.cast eR.symm i)
    have h2 := flowLineRhoR_reflData_apply b J hb k x 0 (Fin.cast eR.symm i)
    rw [neg_zero] at h2
    simp only [Function.comp_apply, Prod.mk.injEq]
    exact ⟨h1, h2⟩

theorem root_swap {w : Word} (hw : w.ordered) (k x : ℝ) :
    N42_1RootCode.root k w.swap (-x) = (N42_1RootCode.root k w x).swap := by
  rw [N42_1RootCode.root_eq_steps (N15_3.ordered_swap hw),
    N42_1RootCode.root_eq_steps hw]
  have hv : IsPiecewiseConstantBoundaryData (w.heights k) (N7_1H.marksF w) :=
    N7_1H.stepsOf_valid k w
  unfold N7_1H.stepsOf
  rw [marksF_swap, word_congr (b := reflData (w.heights k)) (b' := w.swap.heights k),
    word_reflData hv]
  intro y hy
  exact heights_swap w k (fun h => hy (mem_reflJumps.2 h))

end IGBlueprint.Lib.N9_4Mirror
