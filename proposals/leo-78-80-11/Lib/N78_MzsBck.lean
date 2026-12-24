import IGBlueprint.Lib.N78_MzsJon
import IGBlueprint.Lib.N78_MzpBck
import IGBlueprint.Lib.N78_MziEnd

/-!
# Node 78.1, `cx_cond`: the condition `both` on a field gives rays with gap zero

`LndG pos`: `GZ` as one Borel condition on the seed and the ray; `gz_iff`, `gz_side`. **`back_both`**: `N78_Mzp.Back` for `bothF` (the seeds on their sides, the moving line joins
the boundary line, the held line lands with gap zero) and these sets.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzs
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_Mof (Cnd)
open IGBlueprint.Lib.N78_Mzi (FCond wallRay wall_law condH reads_condH)
open IGBlueprint.Lib.N78_Mzp (Back)
open IGBlueprint.Lib.N78_Gpz (land Idx Reg idx_seed measurable_land measurableSet_idx reg_nice)
open IGBlueprint.Lib.N78_Msm (AeGiven pocketRay side_reg seed_one land_seed)

attribute [-instance] IGBlueprint.curveTopology

local notation "Vw" => IGBlueprint.around IGBlueprint.hWin Complex.I

/-- `GZ`, read from the seed and the ray. -/
def LndG (pos : Bool) : Set (ℂ × Ray) :=
  {z | (if pos then 0 < land z.2 + z.1.re else land z.2 + z.1.re < 0) → LandsQ (fun i => exhauster Vw i) z.2 z.1 (realPt (land z.2 + z.1.re)) →
    Idx (if pos then 0 else 1) z.2}

section
attribute [local instance] CurveMeas.sph_borel

theorem lndG_meas (pos : Bool) : MeasurableSet (LndG pos) := by
  have hY : Measurable fun z : ℂ × Ray => land z.2 + z.1.re := (measurable_land.comp measurable_snd).add (Complex.measurable_re.comp measurable_fst)
  have hZ : Measurable fun z : ℂ × Ray => (z.2, z.1, realPt (land z.2 + z.1.re)) :=
    measurable_snd.prodMk (measurable_fst.prodMk (OnePoint.continuous_coe.measurable.comp (Complex.measurable_ofReal.comp hY)))
  refine N78_Bon.meas_imp ?_ (N78_Bon.meas_imp (hZ (measurableSet_landsQ _)) (measurable_snd (measurableSet_idx _)))
  cases pos
  · exact measurableSet_lt hY measurable_const
  · exact measurableSet_lt measurable_const hY
end

/-- **`GZ` is this condition**, for a regular ray. -/
theorem gz_iff {q : ℝ} (hk : flowing q) (pos : Bool) {u : ℂ} (hu : u.im = 1) {γ : Ray} (h1 : γ ∈ Reg q) (h2 : ∀ i, γ i ∈ N22_1.PrefixRegular) :
    GZ u pos γ ↔ (u, γ) ∈ LndG pos := by
  have hV : around hWin u = Vw := around_height hu
  have hn := reg_nice hk h1
  have hl := fun w => lands_iff (V := fun i => exhauster Vw i) (u := u) (fun i => by rw [hV]) (fun i => (h2 i).1) w
  have hi : ∀ y : ℝ, (if pos then 0 < y else y < 0) → (if 0 < y then (0:ℤ) else 1) = if pos then 0 else 1 := fun y hy => by
    cases pos
    · rw [ite_eq_right (not_lt.2 (le_of_lt (show y < 0 from hy)))]; rfl
    · rw [ite_eq_left (show 0 < y from hy)]; rfl
  refine ⟨fun a a1 a2 => ?_, fun a y a1 a2 => ?_⟩
  · have a4 := (hl _).2 a2
    have a5 := a _ a1 a4
    rw [hi _ a1] at a5
    exact (idx_seed hu hn a4 _).1 a5
  · have e := land_seed hu hn a2
    rw [hi _ a1]
    refine (idx_seed hu hn a2 _).2 (a ?_ ?_)
    · show if pos then 0 < land γ + u.re else land γ + u.re < 0
      rw [e]; exact a1
    · show LandsQ _ γ u (realPt (land γ + u.re))
      rw [e]; exact (hl _).1 a2

theorem gz_side {p : PairParameters} (hp : p.good) (σ c pos : Bool) {u : ℂ} (hu : u.im = 1) :
    ∀ᵐ γ ∂sideRayLaw p σ c u, GZ u pos γ ↔ (u, γ) ∈ LndG pos :=
  (side_reg hp σ c hu).mono fun _ h => gz_iff ⟨hp.1.1, hp.1.2⟩ pos hu h.1 h.2

/-- `both` with the sides of the seeds, as a condition on one field and two points. -/
def bothF : FCond := fun p j n z₁ z₂ h =>
  ((onRight (graphPath p.q (movingWord p j) h) z₁ ↔ n = true) ∧ (onRight (graphPath p.q (movingWord p j) h) z₂ ↔ n = false)) ∧ condH p j n z₁ z₂ h

/-- The two rays of such a field. -/
theorem holds_both {p : PairParameters} (hp : p.good) (j n : Bool) {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ H) (hz₂ : z₂ ∈ H) : AeGiven p j fun X h =>
    ∀ (c₁ : (pocketOf X z₁).ofChord X) (c₂ : (pocketOf X z₂).ofChord X), Cnd n X z₁ → Cnd (!n) X z₂ → bothF p j n z₁ z₂ h →
      (pocketSeed X z₁, wallRay p.q 0 (movingWord p j) X z₁ c₁ h) ∈ LndG (!n) ∧
        (pocketSeed X z₂, wallRay p.q (turn p j (flag j (!n))) (movingWord p j) X z₂ c₂ h) ∈ LndG (!n) := by
  intro κ hκ hν hc
  have hk : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  have hG₁ := (N78_Mpk.seed_good hk (movingWord p j) hz₁ 0).1
  have hG₂ := (N78_Mpk.seed_good hk (movingWord p j) hz₂ (turn p j (flag j (!n)))).1
  have b₁ := backJoin p hp j n z₁ hz₁ κ hκ hν hc
  have b₂ := backWall p hp j (!n) (turn p j (flag j (!n))) z₂ hz₂ κ hκ hν hc
  rw [hν] at hG₁ hG₂
  filter_upwards [hc, b₁, b₂, Measure.ae_ae_of_ae_comp hG₁, Measure.ae_ae_of_ae_comp hG₂] with c a1 a2 a3 a6 a7
  by_cases hC : ((pocketOf c z₁).ofChord c ∧ Cnd n c z₁) ∧ (pocketOf c z₂).ofChord c ∧ Cnd (!n) c z₂
  · obtain ⟨⟨hof₁, c1⟩, hof₂, c2⟩ := hC
    obtain ⟨w1, w2, w3, -⟩ := wall_law hp (c' := !j) (θ := 0) (by rw [add_zero]) hz₁ a1.2 a6 c1 hof₁
    obtain ⟨v1, v2, v3, -⟩ := wall_law hp (c' := j) (θ := turn p j (flag j (!n))) (by unfold turn; ring) hz₂ a1.2 a7 c2 hof₂
    have g1 := gz_side hp (flag j n) (!j) (!n) (seed_one c1.1)
    have g2 := gz_side hp (flag j (!n)) j (!n) (seed_one c2.1)
    rw [← w3] at g1
    rw [← v3] at g2
    filter_upwards [a1.1, a2, a3, ae_of_ae_map (w2.comp w1).aemeasurable g1, ae_of_ae_map (v2.comp v1).aemeasurable g2] with h d1 d2 d3 d4 d5
    intro _ _ _ _ hh
    obtain ⟨-, hh2, hh3⟩ := hh
    rw [d1] at hh2
    exact ⟨d4.1 (d2 hof₁ c1.1 c1.2 hh2), d5.1 (d3 hof₂ c2.1 c2.2 hh3)⟩
  · exact ae_of_all _ fun h c₁ c₂ e₁ e₂ => absurd ⟨⟨c₁, e₁⟩, c₂, e₂⟩ hC

/-- The two seeds on their sides, as an event of the field. -/
theorem sides_meas {p : PairParameters} (hp : p.good) (j n : Bool) {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ H) (hz₂ : z₂ ∈ H) :
    MeasurableSet {h : HField | (onRight (graphPath p.q (movingWord p j) h) z₁ ↔ n = true) ∧ (onRight (graphPath p.q (movingWord p j) h) z₂ ↔ n = false)} := by
  have hGm : Measurable (graphPath p.q (movingWord p j)) :=
    (N78_Mpk.given_chord (q := p.q) ⟨hp.1.1, hp.1.2.le⟩ (N5_2.ready_of_legal (N78_Mpk.moving_legal hp j))).1
  have side : ∀ {z : ℂ}, z ∈ H → ∀ s : Bool, MeasurableSet {X : Curve | onRight X z ↔ s = true} := fun {z} hz s => by
    have h1 := (N78_Mof.isOpen_right hz).measurableSet
    cases s
    · convert h1.compl using 1
      ext X; simp
    · convert h1 using 1
      ext X; simp
  have h2 := (hGm (side hz₁ n)).inter (hGm (side hz₂ (!n)))
  convert h2 using 1
  ext h; cases n <;> simp

theorem back_both : Back bothF (fun n => LndG (!n)) (fun n => LndG (!n)) where
  meas _ hp j n z₁ z₂ hz₁ hz₂ := (sides_meas hp j n hz₁ hz₂).nullMeasurableSet.inter (reads_condH.meas _ hp j n z₁ z₂ hz₁ hz₂)
  sides _ _ _ _ _ _ h := h.1
  holds _ hp j n _ _ hz₁ hz₂ := holds_both hp j n hz₁ hz₂

end IGBlueprint.Lib.N78_Mzs
