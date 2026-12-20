import IGBlueprint.Lib.N5_3PocketWordAssemble
import IGBlueprint.Lib.N5_2WeightRead
import IGBlueprint.Lib.N2_3Couple
import IGBlueprint.Lib.N4_1Mk
import InteractingSLE.Spec.Sec5.Cond44Ref
import InteractingSLE.Spec.Sec5.CfRegQ

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
namespace IGBlueprint.Lib.N5_2
open IGBlueprint IGBlueprint.Lib.N5_3

private theorem heights_cum_formula {w : Word} (hw : w.ordered) (k : ℝ) {x : ℝ} (hx : x ∉ w.marks) :
    w.heights k x = if x < 0 then -lam k*(1+w.cum .left |x|) else lam k*(1+w.cum .right |x|) := by
  by_cases h : x < 0
  · rw [if_pos h]
    exact heights_left hw k h (fun i he => hx (Or.inr (Or.inl ⟨i,he⟩)))
  · rw [if_neg h,abs_of_nonneg (le_of_not_gt h)]
    exact heights_right hw k (le_of_not_gt h)

/-- The component word reads the genuine boundary heights away from the
finite pulled candidates. -/
theorem pocketWord_heights_eqOn {k : ℝ} {c : Curve} {p : Pocket} {w : Word}
    (hw : w.ordered) (hp : p.ofChord c) :
    EqOn ((pocketWord p w (-2)).heights k) (p.pocketHeights w k) (p.changes w)ᶜ := by
  let u := pocketWord p w (-2)
  have hm := pocket_atReal_strictMono hp
  have hordered := pocketWord_ordered hp hm w (-2)
  have hmark : u.marks ⊆ p.changes w := pocketWord_marks hp hw _
  intro x hx
  have hx0 : x ≠ 0 := fun he => hx (he ▸ mem_insert _ _)
  have hxm : x ∉ u.marks := fun h => hx (hmark h)
  rw [heights_cum_formula hordered k hxm]
  unfold Pocket.pocketHeights
  by_cases hxr : x ∈ p.side.ray
  · rw [if_pos hxr]
    have hxm' : p.atReal x ∉ w.marks := fun hh => hx (Or.inr ⟨hxr,hh⟩)
    rw [heights_cum_formula hw k hxm']
    have hxR : p.atReal x ∈ p.side.ray := (N4_5ZE.base_pt hp hxr).2
    have he : p.side.sign*|x|=x := by
      cases hs : p.side with
      | left => simp [hs,Side.sign,abs_of_neg (N4_5ZI.ray_left hs hxr)]
      | right => simp [hs,Side.sign,abs_of_pos (N4_5ZI.ray_right hs hxr)]
    have hreadx := pocketWord_cum_pos hp hm w (-2) (abs_pos.2 hx0)
    unfold pocketRadius at hreadx
    rw [he] at hreadx
    cases hs : p.side with
    | left =>
      have hx' := N4_5ZI.ray_left hs hxr
      have hy' := N4_5ZI.ray_left hs hxR
      simp only [hs] at hreadx
      rw [if_pos hx',if_pos hy',hreadx]
    | right =>
      have hx' := N4_5ZI.ray_right hs hxr
      have hy' := N4_5ZI.ray_right hs hxR
      simp only [hs] at hreadx
      rw [if_neg hx'.not_gt,if_neg hy'.not_gt,hreadx]
  · rw [if_neg hxr]
    have hother := pocketWord_other_cum p w (-2) |x| (abs_nonneg _)
    cases hs : p.side with
    | left =>
      have hx' : 0 ≤ x := N4_5ZI.not_ray_left hs hxr
      simp only [hs,Side.opp] at hother
      rw [if_neg hx'.not_gt,hother]
      simp [Side.sign]; ring
    | right =>
      have hx' : x ≤ 0 := N4_5ZI.not_ray_right hs hxr
      have hx'' : x < 0 := lt_of_le_of_ne hx' hx0
      simp only [hs,Side.opp] at hother
      rw [if_pos hx'',hother]
      simp [Side.sign]; ring

/-- The actual unshifted component field is represented by its pulled
genuine marks, with a constant minus-two cumulative on the path bank. -/
theorem eligible_pocket_field_law {k : ℝ} {c : Curve} {p : Pocket} {w : Word}
    (hw : w.ordered) (hp : p.eligible w c) {P : Measure HField} [IsProbabilityMeasure P]
    (hP : PocketFields k w c P) :
    HasLawOn P (p.inPocket k) ((pocketWord p w (-2)).field k) := by
  have hg := hP.1 p hp
  have hp := hp.1
  let u := pocketWord p w (-2)
  have hmark : u.marks ⊆ p.changes w := pocketWord_marks hp hw _
  have hE := pocketWord_heights_eqOn (k := k) hw hp
  have hm := N4_1.mean_spec' k u
  have hm' : InteractingSLE.IsBoundedHarmonicExtension (p.pocketHeights w k) (p.changes w) (u.mean k) :=
    ⟨hm.1,hm.2.1,fun x hx => by rw [←hE hx]; exact hm.2.2 x (fun hz => hx (hmark hz))⟩
  exact ⟨hg.1.aemeasurable,N4_1.map_eq_gffLaw' (N4_1.locInt_mean' k u) ⟨inferInstance,hg.1,hg.2 _ hm'⟩⟩


/-- A force word supplies a finite piecewise-constant boundary
datum, including its passive sites as jump candidates. -/
def wordSteps (k : ℝ) (w : Word) : Steps :=
  ⟨w.heights k,InteractingSLE.Sec5.Cond44Ref.forceJumpFinset w.xL w.xR⟩

theorem wordSteps_valid (k : ℝ) (w : Word) : (wordSteps k w).valid := by
  simpa only [wordSteps,Steps.valid,Word.heights,add_zero] using
    InteractingSLE.Sec5.Cond44Ref.isPiecewiseConstant_forceData k w.ρL w.ρR w.xL w.xR 0

theorem wordSteps_marks (k : ℝ) (w : Word) : ((wordSteps k w).changes:Set ℝ)=w.marks :=
  InteractingSLE.Sec5.Cond44Ref.coe_forceJumpFinset _ _

/-- A field of the word's actual law has its finite boundary datum
as a GFF with boundary data. -/
theorem gff_wordSteps {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → HField}
    {k : ℝ} (hk : 0<k) {w : Word} (hw : w.ordered)
    (hm : Measurable H) (hLaw : P.map H=w.field k) :
    InteractingSLE.IsGFFWithBoundaryData P H (wordSteps k w).value (wordSteps k w).changes := by
  obtain ⟨e,X,h,F,B,hP,hXm,hC,hr,he⟩ :=
    N2_3.isCoupledLaw_data (N4_1.coupled_spec hk hw)
  have hmap : e.law.map h=w.field k := by
    have hh := N4_1.coupled_snd' hk hw
    rwa [he,Measure.map_map measurable_snd (hXm.prodMk hC.2.1)] at hh
  change InteractingSLE.IsGFFWithBoundaryData P H (w.heights k) ((wordSteps k w).changes:Set ℝ)
  rw [wordSteps_marks]
  exact InteractingSLE.Sec5.CfRegQ.isGFFWithBoundaryData_of_map_eq ⟨hC.2.1,hC.2.2.1⟩ hm (hmap.trans hLaw.symm)

/-- In an eligible disk the actual conditional field has the
word datum whose bank facing the holder has total weight minus two. -/
theorem gff_eligible_pocket {k : ℝ} (hk : 0<k) {w : Word} (hw : w.ordered)
    {c : Curve} {p : Pocket} (hp : p.eligible w c) {P : Measure HField} [IsProbabilityMeasure P]
    (hP : PocketFields k w c P) :
    InteractingSLE.IsGFFWithBoundaryData P (p.inPocket k)
      (wordSteps k (pocketWord p w (-2))).value (wordSteps k (pocketWord p w (-2))).changes := by
  have hLaw := eligible_pocket_field_law hw hp hP
  exact gff_wordSteps hk (pocketWord_ordered hp.1 (pocket_atReal_strictMono hp.1) w (-2)) (hP.1 p hp).1 hLaw.2

end IGBlueprint.Lib.N5_2
