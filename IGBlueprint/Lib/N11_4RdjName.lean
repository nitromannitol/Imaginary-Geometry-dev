import IGBlueprint.Lib.N11_4RdjGlue
import IGBlueprint.Lib.N11_4RdmDep

/-!
# Node 11.4, `JoinPart`: the pieces in the words of the statement

`Named`: the labels and the heights of the copy are those of the two junctions. `mids`: on the test the record and the missing
ends are read in the three pieces. `join_data`: the data of the statement, chosen from the labels and the two heights alone.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Rdj

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4Protected
open IGBlueprint.Lib.N11_4ProtectedStroke IGBlueprint.R11w.Redrawn IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdn

variable {J₀ J₁ : Junction} {D₀ D₁ : ℝ}

/-- `tubeOK_of` for the broad tube. -/
theorem tubeOK_wide {J : Junction} (h : J.OK) : TubeOK (wide (J.A.mid J.i)) J.e J.L := by
  obtain ⟨v1, v2, -, -, v5, -, -⟩ := h.valid.1 J.i
  have t := h.models.midThrough J.i
  have O := tubeOK_of h
  exact ⟨h.pos, v1, v2, v5, t.1.banks, t.1.banks, fun _ h => h, O.off, O.ext⟩

theorem box_eq {J : Junction} (h : J.OK) : (box₀ J).box = (J.A.mid J.i).B := (h.models.midBox J.i).box
theorem outer_eq {J : Junction} (h : J.OK) : (box₀ J).outer = (J.A.mid J.i).broad := (h.models.midBox J.i).outer

section names

variable (ok₀ : J₀.OK) (ok₁ : J₁.OK) (hbot : J₀.e = .bottom) (htop : J₁.e = .top)
include ok₀ hbot

theorem name_fst (x : Curve) : (box₀ J₀).box.crossing (piA J₀ D₀ x) = fst₀ (J₀.A.mid J₀.i).B (h₀ J₀ D₀) x := by
  unfold piA fst₀; rw [box_eq ok₀, hbot]

theorem name_rst (x : Curve) : piB J₀ D₀ x = rst₀ (J₀.A.mid J₀.i).B (h₀ J₀ D₀) x := by
  unfold piB rst₀; rw [box_eq ok₀, hbot]

theorem name_piA (x : Curve) : piA J₀ D₀ x = (J₀.A.mid J₀.i).B.toW (zoomEnd .bottom (h₀ J₀ D₀) x) := by
  unfold piA; rw [box_eq ok₀, hbot]

omit ok₀ in
theorem name_glue (t : Curve × Curve) : glue J₀ D₀ t = lab (h₀ J₀ D₀) t := by
  unfold glue lab; rw [hbot]

omit ok₀ hbot
include ok₁ htop

theorem name_arm (y : Curve) : arm J₁ D₁ y = armT (J₁.A.mid J₁.i).B (h₁ J₁ D₁) y := by
  unfold arm armT; rw [show (box₁ J₁).box = _ from box_eq ok₁, htop]

theorem name_tail (y : Curve) : tail₁ J₁ D₁ y = tl (J₁.A.mid J₁.i).B (h₁ J₁ D₁) y := by
  unfold tail₁ tl; rw [show (box₁ J₁).box = _ from box_eq ok₁, htop]

end names

/-- On the test the record and the missing ends are the pieces. -/
theorem mids (ok₀ : J₀.OK) (ok₁ : J₁.OK) (hbot : J₀.e = .bottom) (htop : J₁.e = .top) (hL : J₀.L = J₁.L)
    (hh : 80 * J₀.L ≤ h₀ J₀ D₀ + h₁ J₁ D₁) {g : PairOfCuts} (g0 : g .bottom = (J₀.A.mid J₀.i).gate .bottom (h₀ J₀ D₀))
    (g1 : g .top = (J₁.A.mid J₁.i).gate .top (h₁ J₁ D₁)) {x : Curve} (hx : Middle x)
    (u0 : (J₀.A.mid J₀.i).fits .bottom (h₀ J₀ D₀) false x) (u1 : (J₁.A.mid J₁.i).fits .top (h₁ J₁ D₁) false x) :
    (x.betweenCuts g, x.ends g) =
      (glue J₀ D₀ ((box₀ J₀).box.crossing (piA J₀ D₀ x), arm J₁ D₁ (piB J₀ D₀ x)),
        outs J₀ J₁ D₀ D₁ (piA J₀ D₀ x, tail₁ J₁ D₁ (piB J₀ D₀ x))) ∧
      (box₁ J₁).outer.follows (tail₁ J₁ D₁ (piB J₀ D₀ x)) := by
  have O₀ := tubeOK_wide ok₀
  have O₁ := tubeOK_wide ok₁
  have L0 := O₀.pos
  rw [hbot] at O₀
  rw [htop, ← hL] at O₁
  have hc := N11_3Fin.run_cont x
  obtain ⟨a, τ, b, t⟩ := times_of O₀ O₁ (by linarith) hx.1 u0 u1
  have E₀ : (J₀.A.mid J₀.i).B.valid := O₀.box
  have E₁ : (J₁.A.mid J₁.i).B.valid := O₁.box
  have et : tail₁ J₁ D₁ (piB J₀ D₀ x) = seg (fun u => zm .top (h₁ J₁ D₁) (x.run u)) b 1 := by
    rw [name_tail ok₁ htop, name_rst ok₀ hbot, t.rst_eq E₀, t.tl_eq E₁]
  refine ⟨Prod.ext ?_ (funext fun e => ?_), ?_⟩
  · show x.betweenCuts g = glue J₀ D₀ _
    rw [name_glue hbot, name_fst ok₀ hbot, name_arm ok₁ htop, name_rst ok₀ hbot, t.lab_eq E₀ E₁,
      t.between_eq E₀ E₁ hx.2.1 g0 g1]
  · cases e
    · show x.ends g .bottom = zoomEnd J₀.e (-(h₀ J₀ D₀)) ((box₀ J₀).box.toV (piA J₀ D₀ x))
      rw [t.end₀ E₀ g0, box_eq ok₀, name_piA ok₀ hbot, t.toV_eq E₀, hbot, unzoom_seg _ _ hc I0 t.ma]
    · show x.ends g .top = (zoomEnd J₁.e (-(h₁ J₁ D₁)) (tail₁ J₁ D₁ (piB J₀ D₀ x))).rev
      rw [t.end₁ E₁ g1, et, htop, unzoom_seg _ _ hc t.mb I1, seg_rev hc t.mb I1]
  · rw [et, show (box₁ J₁).outer = _ from outer_eq ok₁]
    exact t.high

/-- The chord between usable shields is a chord of the middle. -/
theorem ae_middle {k : ℝ} (hk : ordinary k) {p : Profile} (h1 : p.one = none) {S : Shields} (hp : p.valid) (hS : usable S) :
    ∀ᵐ x ∂p.redraw k S, Middle x := by
  have hg := (redraw_good hk hp hS).1
  rw [← redrawData_law]
  filter_upwards [R11w.Rdm.redraw_inner hk h1 hS] with x ⟨⟨h2, h3, h4⟩, h5, h6⟩
  refine ⟨⟨h3, h5, ?_⟩, h2, h6.trans hg.2.2⟩
  have e : closure (Ioo (0:ℝ) 1) = Icc 0 1 := closure_Ioo zero_ne_one
  have hc : ContinuousOn x.run (closure (Ioo (0:ℝ) 1)) := e ▸ N11_3Fin.run_cont x
  show x.run '' Icc 0 1 ⊆ _
  rw [← e]
  exact hc.image_closure.trans (closure_mono h4)

/-- What the data of the statement have to satisfy. -/
structure Good (A₀ A₁ : ArcLabel) (H₀ H₁ : ℝ) (T : Set Curve) (Ch : Set (Curve × Curve)) : Prop where
  meas : MeasurableSet Ch
  mem : ∀ x ∈ T, (fst₀ A₀.B H₀ x, armT A₁.B H₁ (rst₀ A₀.B H₀ x)) ∈ Ch
  back : ∀ x, Middle x → Outer A₀ A₁ H₀ H₁ x → (fst₀ A₀.B H₀ x, armT A₁.B H₁ (rst₀ A₀.B H₀ x)) ∈ Ch → x ∈ T

/-- The test on the crossing and the arc alone. -/
theorem exists_good {A₀ A₁ : ArcLabel} {L H₀ H₁ : ℝ} (O₀ : TubeOK (wide A₀) .bottom L) (O₁ : TubeOK (wide A₁) .top L)
    (v₀ : A₀.broad.valid) (v₁ : A₁.broad.valid) (hh : 44 * L ≤ H₀ + H₁) {T : Set Curve} (mT : MeasurableSet T)
    (hT : ∀ x, x ∈ T ↔ Middle x ∧ A₀.fits .bottom H₀ false x ∧ A₁.fits .top H₁ false x) :
    ∃ Ch, Good A₀ A₁ H₀ H₁ T Ch := by
  have E₀ : A₀.B.valid := O₀.box
  have E₁ : A₁.B.valid := O₁.box
  have m1 : Measurable (fst₀ A₀.B H₀) := (meas_crossing E₀).comp ((meas_toW E₀).comp (meas_zoom _ _))
  have m2 : Measurable (rst₀ A₀.B H₀) := (meas_zoom _ _).comp ((meas_fromW E₀).comp (meas_zoom _ _))
  have m3 : Measurable (armT A₁.B H₁) :=
    (meas_zoom _ _).comp ((N37_3.measurable_through (v_closed E₁)).comp (meas_zoom _ _))
  have m4 : Measurable (tl A₁.B H₁) := meas_rest (meas_zoom _ _) (v_closed E₁)
  have m5 : Measurable fun x : Curve => A₀.B.toV (A₀.B.toW (zoomEnd .bottom H₀ x)) :=
    (meas_toV E₀).comp ((meas_toW E₀).comp (meas_zoom _ _))
  have m6 : Measurable fun x : Curve => (zoomEnd .top H₁ (rst₀ A₀.B H₀ x)).through A₁.B.v :=
    (N37_3.measurable_through (v_closed E₁)).comp ((meas_zoom _ _).comp m2)
  have mO : MeasurableSet {x | Outer A₀ A₁ H₀ H₁ x} :=
    ((meas_follows v₀).preimage (meas_rev.comp m5)).inter (((meas_finish (v_closed E₀)).preimage m5).inter
      (((meas_finish (v_closed E₁)).preimage m6).inter ((meas_follows v₁).preimage (m4.comp m2))))
  obtain ⟨Ch, a, b, c⟩ := exists_sep (f := fun x => (fst₀ A₀.B H₀ x, armT A₁.B H₁ (rst₀ A₀.B H₀ x)))
    (m1.prodMk (m3.comp m2)) mT (N9_4Fin.measurableSet_middle.inter mO) (by
      rintro x ⟨hx, ho⟩ x' hx' e
      obtain ⟨hm, u0, u1⟩ := (hT x').1 hx'
      have hx1 : Middle x := hx
      obtain ⟨r0, r1⟩ := down O₀ O₁ hh hx1.1 hx1.2.1 hm.1 hm.2.1 u0 u1 ho (congrArg Prod.fst e) (congrArg Prod.snd e)
      exact (hT x).2 ⟨hx1, r0, r1⟩)
  exact ⟨Ch, a, b, fun x hx ho => c x ⟨hx, ho⟩⟩

/-- The choice of the test. -/
def chOf (A₀ A₁ : ArcLabel) (H₀ H₁ : ℝ) (T : Set Curve) : Set (Curve × Curve) :=
  if h : ∃ Ch, Good A₀ A₁ H₀ H₁ T Ch then h.choose else univ

theorem chOf_good {A₀ A₁ : ArcLabel} {H₀ H₁ : ℝ} {T : Set Curve} (h : ∃ Ch, Good A₀ A₁ H₀ H₁ T Ch) :
    Good A₀ A₁ H₀ H₁ T (chOf A₀ A₁ H₀ H₁ T) := by
  unfold chOf; rw [dite_eq_left h]; exact h.choose_spec

theorem chOf_meas (A₀ A₁ : ArcLabel) (H₀ H₁ : ℝ) (T : Set Curve) : MeasurableSet (chOf A₀ A₁ H₀ H₁ T) := by
  by_cases h : ∃ Ch, Good A₀ A₁ H₀ H₁ T Ch
  · exact (chOf_good h).meas
  · unfold chOf; rw [dite_eq_right h]; exact .univ

end IGBlueprint.Lib.N11_4Rdj

end
