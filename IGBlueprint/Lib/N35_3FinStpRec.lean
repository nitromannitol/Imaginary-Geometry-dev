import IGBlueprint.Lib.N35_3FinStpRead
import IGBlueprint.Lib.N27_1DiskCongr

/-!
# Node 35.3: the moved word, the pulled field and the automorphism as Borel functions of a record

* `measurable_pull35`: the moved word is Borel in the automorphism and the word.
* `measurable_moved35`: the pulled field is Borel in the automorphism and the field.
* `recAut35`: for each integer `k`, a Borel function of the record of a radial branch; for one `k` it is the
  automorphism which sends the centre of the disk to the image of a given point.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_3

open IGBlueprint IGBlueprint.Lib
open InteractingSLE.Sec2.Assembly (PCode enc)
open IGBlueprint.Lib.N21_1Pair (diskMapRead measurable_diskMapRead decodeAngle_enc)

/-! ### Words -/

theorem measurable_option_map35 {Ω A B : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    [Nonempty A] {o : Ω → Option A} (ho : Measurable o) {g : Ω × A → B} (hg : Measurable g) :
    Measurable fun ω => (o ω).map fun x => g (ω, x) := by
  let x₀ : A := Classical.arbitrary A
  have h1 : Measurable fun o : Option A => o.getD x₀ := by
    intro S hS
    have e : (fun o : Option A => o.getD x₀) ⁻¹' S = some '' S ∪ {o | o = none ∧ x₀ ∈ S} := by
      ext o; cases o <;> simp
    rw [e]
    have hsome : MeasurableSet (some '' S) :=
      MeasurableSpace.measurableSet_generateFrom (mem_insert_of_mem _ ⟨S, hS, rfl⟩)
    refine hsome.union ?_
    by_cases h : x₀ ∈ S
    · have : {o : Option A | o = none ∧ x₀ ∈ S} = {none} := by ext o; simp [h]
      rw [this]; exact MeasurableSpace.measurableSet_generateFrom (mem_insert _ _)
    · have : {o : Option A | o = none ∧ x₀ ∈ S} = ∅ := by ext o; simp [h]
      rw [this]; exact MeasurableSet.empty
  have h2 : MeasurableSet {ω | o ω = none} :=
    ho (MeasurableSpace.measurableSet_generateFrom (mem_insert _ _) : MeasurableSet ({none} : Set (Option A)))
  have e : (fun ω => (o ω).map fun x => g (ω, x)) = fun ω => if o ω = none then none else
      some (g (ω, (o ω).getD x₀)) := by
    funext ω
    cases h : o ω <;> simp
  rw [e]
  exact Measurable.ite h2 measurable_const
    (N21_3.measurable_some_comp (hg.comp (measurable_id.prodMk (h1.comp ho))))

theorem measurable_lift35 : Measurable fun p : (ℝ × ℂ) × ℝ => lift35 p.1.1 p.1.2 p.2 := by
  unfold lift35
  have h1 : Measurable fun p : (ℝ × ℂ) × ℝ => p.2 - p.1.1 := measurable_snd.sub measurable_fst.fst
  refine h1.sub (Measurable.const_mul ?_ 2)
  exact Complex.measurable_arg.comp (measurable_const.sub
    ((continuous_star.measurable.comp measurable_fst.snd).mul (continuous_cis35.measurable.comp h1)))

theorem measurable_word_iff35 {Ω : Type} [MeasurableSpace Ω] {f : Ω → CircleWord}
    (h1 : Measurable fun ω => (f ω).w) (h2 : ∀ i : ℕ, Measurable fun ω => (f ω).data[i]?) : Measurable f :=
  measurable_comap_iff.2 (h1.prodMk (measurable_comap_iff.2 (measurable_pi_iff.2 h2)))

theorem measurable_pull35 : Measurable fun p : (ℝ × ℂ) × CircleWord => pull35 p.1.1 p.1.2 p.2 := by
  refine measurable_word_iff35 ?_ fun i => ?_
  · exact measurable_lift35.comp (measurable_fst.prodMk (RMk.measurable_cw.comp measurable_snd))
  · have e : (fun p : (ℝ × ℂ) × CircleWord => (pull35 p.1.1 p.1.2 p.2).data[i]?) =
        fun p => (p.2.data[i]?).map fun x : ℝ × ℝ × ℤ => (lift35 p.1.1 p.1.2 x.1, x.2) := by
      funext p; exact List.getElem?_map
    rw [e]
    exact measurable_option_map35 (o := fun p : (ℝ × ℂ) × CircleWord => p.2.data[i]?)
      ((RMk.measurable_getElem i).comp measurable_snd)
      (g := fun q : ((ℝ × ℂ) × CircleWord) × (ℝ × ℝ × ℤ) => (lift35 q.1.1.1 q.1.1.2 q.2.1, q.2.2))
      ((measurable_lift35.comp (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd)

/-! ### Fields -/

theorem measurable_mobInv35 (z : ℂ) : Measurable fun y : Aut35 => mobInv35 y.1 y.2 z := by
  unfold mobInv35
  have h1 : Measurable fun y : Aut35 => cis (-y.1) * z :=
    (continuous_cis35.measurable.comp measurable_fst.neg).mul_const z
  have h2 : Measurable fun y : Aut35 => (y.2 : ℂ) := measurable_subtype_coe.comp measurable_snd
  exact (h1.sub h2).div (measurable_const.sub ((continuous_star.measurable.comp h2).mul h1))

theorem measurable_moved35 (σ : ℝ) :
    Measurable fun p : Aut35 × DiskField => coordField dWin (mob35 p.1.1 p.1.2) (marg35 p.1.1 p.1.2) σ p.2 := by
  have hD : points dWin = D := N21_1Pair.points_diskWin
  have hin : ∀ z ∈ points dWin, z ∈ D := fun z hz => hD ▸ hz
  have hout : ∀ z ∈ D, z ∈ points dWin := fun z hz => hD.symm ▸ hz
  have hn : ∀ z ∈ D, ‖z‖ ≤ 1 := fun z hz => (mem_ball_zero_iff.1 hz).le
  have hleft : ∀ (y : Aut35), ∀ z ∈ points dWin, mobInv35 y.1 y.2 (mob35 y.1 y.2 z) = z := fun y z hz =>
    mobInv_mob35 y.1 y.2.2 (hn z (hin z hz))
  have himg : ∀ (y : Aut35), mob35 y.1 y.2 '' points dWin = points dWin := fun y => by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hout _ (mob_mem35 _ y.2.2 (hin x hx))
    · intro hz
      exact ⟨mobInv35 y.1 y.2 z, hout _ (mobInv_mem35 _ y.2.2 (hin z hz)),
        mob_mobInv35 _ y.2.2 (hn z (hin z hz))⟩
  refine N4_6FieldRandom.measurable_pullAdd_family (Ω := Aut35) (U := dWin) (V := dWin)
    (F := fun y => mob35 y.1 y.2) (G := fun y => mobInv35 y.1 y.2) (b := fun y z => -σ * marg35 y.1 y.2 z)
    (fun y z hz => (hasDerivAt_mob35 _ y.2.2 (hin z hz)).differentiableAt.differentiableWithinAt)
    (fun y x hx x' hx' h => by rw [← hleft y x hx, ← hleft y x' hx', h])
    (fun y z hz => hout _ (mob_mem35 _ y.2.2 (hin z hz)))
    (fun y => by rw [hD]; exact continuousOn_const.mul (continuousOn_marg35 y.1 y.2.2))
    (fun y z hz => hleft y z hz) (fun z => ?_) measurable_mobInv35 ?_
  · have e : {y : Aut35 | z ∈ mob35 y.1 y.2 '' points dWin} = {_y | z ∈ points dWin} := by
      ext y
      show z ∈ mob35 y.1 y.2 '' points dWin ↔ _
      rw [himg y]; rfl
    rw [e]; exact MeasurableSet.const _
  · refine Measurable.const_mul ?_ (-σ)
    unfold marg35
    have h1 : Measurable fun p : Aut35 × ℂ => ((p.1.2 : ℂ)) :=
      measurable_subtype_coe.comp measurable_fst.snd
    exact measurable_fst.fst.sub (Measurable.const_mul (Complex.measurable_arg.comp
      (measurable_const.add ((continuous_star.measurable.comp h1).mul measurable_snd))) 2)

/-! ### Reading the automorphism from a record -/

/-- The image of `z` under the map of the record. -/
def recMap35 (z : ℂ) (x : RMk.Rec) : ℂ := diskMapRead (enc x.2.1.1, x.1, z)

theorem measurable_recMap35 (z : ℂ) : Measurable (recMap35 z) :=
  measurable_diskMapRead.comp ((IGBlueprint.Lib.OneStrong.measurable_enc.comp measurable_snd.fst.fst).prodMk
    (measurable_fst.prodMk measurable_const))

theorem recMap_eq35 {r : Radial} (hW : Continuous r.W) (a : CircleWord) (p : ℝ≥0) {z : ℂ} (hz : z ∈ r.dom p) :
    recMap35 z (r.record a p) = r.g p z := by
  have hc : Continuous fun s => r.W (min p s) := hW.comp (continuous_const.min continuous_id)
  have h : EqOn (fun s => r.W (min p s)) r.W (Iic p) := fun s hs => by
    show r.W (min p s) = r.W s
    rw [min_eq_right hs]
  change (if z ∈ radialDomain (N21_1Pair.decodeAngle (enc fun s => r.W (min p s))) p then
    radialMap (N21_1Pair.decodeAngle (enc fun s => r.W (min p s))) p z else 0) = _
  rw [decodeAngle_enc hc, N27_1.DiskCongr.radialDomain_congr h, N27_1.DiskCongr.radialMap_congr h]
  exact ite_eq_left hz

end IGBlueprint.Lib.N35_3
