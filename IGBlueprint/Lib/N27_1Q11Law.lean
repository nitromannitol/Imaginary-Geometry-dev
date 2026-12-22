import IGBlueprint.Lib.N27_1Q9
import IGBlueprint.Lib.N27_1Q4

/-!
# Node 27.1, piece Q11: laws of consistent sequences, and the kernel in a chart

`seq_law`: two random sequences, each determined by any late member through the same maps, agree in law if their
members agree in law. `ker_img`: the kernel `rayKer` of the exit ray in the image of a window is the image of the
kernel in the window, for almost every field of a proper domain.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_1Q11

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N22_1Fin (RayPath rayCode rayDecode Adm rayCond)
open IGBlueprint.Lib.N24_3Fin
open IGBlueprint.Lib.N21_2Fin (GivenL)
open IGBlueprint.Lib.N27_1Q4 (rayKer)

/-! ### Consistent sequences -/

section Seq

variable {E : Type} [MeasurableSpace E]

/-- The first members, read from the member `n`. -/
def unroll (κ : ℕ → E → E) : ℕ → E → ℕ → E
  | 0, y => fun _ => y
  | n + 1, y => fun i => if i ≤ n then unroll κ n (κ n y) i else y

theorem measurable_unroll {κ : ℕ → E → E} (hκ : ∀ n, Measurable (κ n)) (n i : ℕ) :
    Measurable fun y => unroll κ n y i := by
  induction n with
  | zero => exact measurable_id
  | succ n ih =>
    unfold unroll
    split_ifs
    · exact ih.comp (hκ n)
    · exact measurable_id

omit [MeasurableSpace E] in
theorem unroll_eq {κ : ℕ → E → E} {y : ℕ → E} (h : ∀ n, κ n (y (n + 1)) = y n) (n : ℕ) :
    ∀ i ≤ n, unroll κ n (y n) i = y i := by
  induction n with
  | zero => intro i hi; rw [Nat.le_zero.1 hi]; rfl
  | succ n ih =>
    intro i hi
    show (if i ≤ n then unroll κ n (κ n (y (n + 1))) i else y (n + 1)) = y i
    split_ifs with h1
    · rw [h n]; exact ih i h1
    · rw [show i = n + 1 by omega]

/-- **Consistent sequences with the same members in law have the same law.** -/
theorem seq_law {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsFiniteMeasure P₁] [IsFiniteMeasure P₂] {Y : Ω₁ → ℕ → E} {Z : Ω₂ → ℕ → E} (hY : Measurable Y)
    (hZ : Measurable Z) {κ : ℕ → E → E} (hκ : ∀ n, Measurable (κ n))
    (cY : ∀ᵐ x ∂P₁, ∀ n, κ n (Y x (n + 1)) = Y x n) (cZ : ∀ᵐ x ∂P₂, ∀ n, κ n (Z x (n + 1)) = Z x n)
    (hl : ∀ n, P₁.map (fun x => Y x n) = P₂.map fun x => Z x n) : P₁.map Y = P₂.map Z := by
  have key : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : Ω → ℕ → E}, Measurable W →
      (∀ᵐ x ∂P, ∀ n, κ n (W x (n + 1)) = W x n) → ∀ I : Finset ℕ, (P.map W).map I.restrict =
        (P.map fun x => W x (I.sup id)).map fun y (i : I) => unroll κ (I.sup id) y i := by
    intro Ω _ P W hW cW I
    have h1 : Measurable fun y (i : I) => unroll κ (I.sup id) y i :=
      measurable_pi_iff.2 fun i => measurable_unroll hκ _ _
    have h2 : Measurable fun x => W x (I.sup id) := (measurable_pi_apply _).comp hW
    rw [Measure.map_map (Finset.measurable_restrict I) hW, Measure.map_map h1 h2]
    refine Measure.map_congr ?_
    filter_upwards [cW] with x hx
    funext i
    exact (unroll_eq hx _ i (Finset.le_sup (f := id) i.2)).symm
  refine IsProjectiveLimit.unique (P := fun I : Finset ℕ => (P₂.map Z).map I.restrict) (fun I => ?_) fun I => rfl
  exact (key hY cY I).trans ((congrArg _ (hl _)).trans (key hZ cZ I).symm)

end Seq

/-! ### The kernel in a chart -/

/-- The regular conditional law of the exit ray is the kernel. -/
theorem rayCond_ker {p : Seed} (hp : p.good) {U V O : Window} {m : ℂ → ℝ} (hU : properData U m)
    (h0 : (0 : ℂ) ∈ points V) (hVc : IsConnected (points V)) (hVO : insideCompactly V O)
    (hOU : insideCompactly O U) [IsFiniteMeasure (exitJoint p m V U)] :
    ∀ᵐ u ∂(gffLaw U m).map (restrictField O), rayCond (exitJoint p m V U) O u = rayKer hp V O u := by
  have hO := le_of_inside hOU
  have hV : exitWindow V U := ⟨h0, hVc, hVO.1, hVO.2.trans (subset_closure.trans hOU.2)⟩
  have hE := (joint_spec (N27_5FinLR.oneExit hp) hU hV).1
  have hP : IsProbabilityMeasure (exitJoint p m V U) := hE.1.1
  obtain ⟨T, M₁, S⟩ := N22_1Fin.exists_setup hp hU h0 hOU hVO
  have h1 := N27_1Q4.setup_given S
  rw [N22_1Fin.eq_exitJoint (N22_1Fin.uniqueExit p hp U m hU V hV) S.prescription] at h1
  have hR : Measurable (restrictField O : Fld U → Fld O) := N2_3R.measurable_restrictField hO
  have h2 := h1.coarsen hR (K' := rayKer hp V O) (ae_of_all _ fun x => Kernel.comap_apply _ _ _)
  have h3 := N27_5FinLR.givenL_unique (N27_1Q9.rayCond_given (exitJoint p m V U) hO) h2
  have h5 : (exitJoint p m V U).map Prod.snd = gffLaw U m := N22_1Fin.gff_map_eq hU hE.1
  have e : (gffLaw U m).map (restrictField O) = (exitJoint p m V U).map fun x => restrictField O x.2 := by
    rw [← h5, Measure.map_map hR measurable_snd]; rfl
  rw [e]
  exact h3

section Chart

variable {U V : Window} {f g : ℂ → ℂ} {a : ℂ → ℝ} {C O : Set ℂ} {h : ℝ} {C' O' : Set ℂ} {h' : ℝ} {B : Window}

/-- The image of a window compactly inside another. -/
theorem img_inside (c : Ch (points U) (points V) f g a) {B Q : Window} (hBQ : insideCompactly B Q) (hQ : Q ≤ U) :
    insideCompactly (win (f '' points B)) (win (f '' points Q)) := by
  have hB : insideCompactly B U := ⟨hBQ.1, hBQ.2.trans hQ⟩
  have h1 := img_closure c hB
  unfold insideCompactly
  rw [img_points c (le_of_inside hB), img_points c hQ, h1]
  exact ⟨hB.1.image_of_continuousOn (c.fd.continuousOn.mono hB.2), image_mono hBQ.2⟩

/-- **The kernel in a chart.** -/
theorem ker_img (X : Ctx U V f g a C O h C' O' h' B) {p : Seed} (hp : p.good) (hF : Flat p) {m₀ : ℂ → ℝ}
    (hm : properData U m₀) {Q : Window} (hQ : exitWindow Q U) (hBQ : insideCompactly B Q) :
    ∀ᵐ v ∂(gffLaw U m₀).map (restrictField Q),
      rayKer hp (win (f '' points B)) (win (f '' points Q))
          (pullAdd (win (f '' points Q)) g (fun z => -p.σ * a z) v) =
        (rayKer hp B Q v).map fun s => rayCode (imgM X (rayDecode s)) := by
  have hO := N27_5FinLR.oneExit hp
  have hV := img_data X.S.c hm p.σ
  have hB := img_exit X.S.c X.exB
  have hQ' := img_exit X.S.c hQ
  have hQU := le_of_inside hQ.2.2
  have hQV := img_le X.S.c hQU
  have hE := (joint_spec hO hm X.exB).1
  have hE' := (joint_spec hO hV hB).1
  have : IsProbabilityMeasure (exitJoint p m₀ B U) := hE.1.1
  have : IsProbabilityMeasure (exitJoint p (meanI g a p.σ m₀) (win (f '' points B)) V) := hE'.1.1
  have h1 := N27_1Q9.rayCond_img X hp hF hm hQ hBQ
  have h2 := rayCond_ker hp hm X.exB.1 X.exB.2.1 hBQ hQ.2.2
  have h3 := rayCond_ker hp hV hB.1 hB.2.1 (img_inside X.S.c hBQ hQU) hQ'.2.2
  have hS := N27_1Q9.meas_there X.S.c hQU p.σ
  have hR : Measurable (restrictField Q : Fld U → Fld Q) := N2_3R.measurable_restrictField hQU
  have hR' : Measurable (restrictField (win (f '' points Q)) : Fld V → _) := N2_3R.measurable_restrictField hQV
  -- the law of the field of the image
  have h5 : (exitJoint p m₀ B U).map Prod.snd = gffLaw U m₀ := N22_1Fin.gff_map_eq hm hE.1
  have h6 : (exitJoint p (meanI g a p.σ m₀) (win (f '' points B)) V).map Prod.snd = gffLaw V (meanI g a p.σ m₀) :=
    N22_1Fin.gff_map_eq hV hE'.1
  have hl : (gffLaw V (meanI g a p.σ m₀)).map (restrictField (win (f '' points Q))) =
      ((gffLaw U m₀).map (restrictField Q)).map
        (pullAdd (win (f '' points Q)) g (fun z => -p.σ * a z)) := by
    rw [← h6, law_img X hF hO hm, Measure.map_map measurable_snd (push_meas X p.σ),
      Measure.map_map hR' (measurable_snd.comp (push_meas X p.σ)), Measure.map_map hS hR, ← h5,
      Measure.map_map (hS.comp hR) measurable_snd]
    congr 1
    funext x
    exact (fldI_restrict X.S.c hQU hQV (img_bij X.S.c hQU) p.σ x.2).symm
  rw [hl] at h1 h3
  have h7 : ∀ᵐ v ∂(gffLaw U m₀).map (restrictField Q), ∀ᵐ s ∂rayCond (exitJoint p m₀ B U) Q v,
      Adm p B (rayDecode s) := by
    have h8 := N27_1Q9.rayCond_adm (J := exitJoint p m₀ B U) hQU (p := p) (B := B) hE.2.1
    have e : (gffLaw U m₀).map (restrictField Q) = (exitJoint p m₀ B U).map fun x => restrictField Q x.2 := by
      rw [← h5, Measure.map_map hR measurable_snd]; rfl
    rwa [e]
  filter_upwards [ae_of_ae_map hS.aemeasurable h1, ae_of_ae_map hS.aemeasurable h3, h2, h7] with v v1 v2 v3 v4
  rw [← v2, v1, N27_1Q9.back_there X.S.c hQU, ← v3]
  refine Measure.map_congr ?_
  filter_upwards [v4] with s hs
  rw [imgM_eq X hs]

end Chart

end IGBlueprint.Lib.N27_1Q11
