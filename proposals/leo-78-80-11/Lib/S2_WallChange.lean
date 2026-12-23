import IGBlueprint.Lib.S2_WallChangeA
import IGBlueprint.Lib.S2_WallChangeB

section
/-!
# 11.4, `redraw_record`: a set of records which is null for the protected chord on the tube test is
null for the redrawn chord on the same test

(IG.tex, lem:stripfactor, "Comparison with the middle reference", last paragraph.)

This file is a ROOT. The redrawn chord is read at the first hit of `w` (`redrawn_data`, from the named
statement `RedrawPieces`); it needs no departure or arrival comparison. The protected chord is read as a stroke
through the two boxes of the same junctions (`strokes_of_rec`, with the records of the redrawn chord
among its records), from `Pieces` and `ReadPieces0`. What is not proved here about the passage between
the two chords is `ChordCompare`: a statement on the two chords after departures with the same
crossing. The single transition on both sides is proved here.
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Root11_4Redraw

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4Protected
open IGBlueprint.Lib.N11_4Gate IGBlueprint.Lib.N11_4ProtectedStroke
open IGBlueprint.R11w.Redrawn IGBlueprint.R11w.Rec

/-- `ReadPieces`, for copies of labels without the condition on unused shield labels. -/
def ReadPieces0 (k : ℝ) (p : Profile) : Prop :=
  ∀ (c : Side → Curve), ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Admissible0 p L A → ∀ J₀ J₁ : Junction,
    MidChord.Ends J₀ J₁ → J₀.e = .bottom → J₁.e = .top → J₀.p = p → J₀.L = L → J₀.A = A .bottom → J₁.A = A .top →
    ∃ Dmin : ℝ, ∀ C : Copy A, C.compatible → ∀ D : ℝ, p.clearEnds (D - 40*L) → ∀ out, ∀ D₀ D₁ : ℝ,
      Dmin ≤ D₀ → Dmin ≤ D₁ →
      C.label out .bottom = J₀.A.mid J₀.i → C.label out .top = J₁.A.mid J₁.i →
      C.height L D out .bottom = h₀ J₀ D₀ → C.height L D out .top = h₁ J₁ D₁ →
        ReadUp k J₀ J₁ (base k p) c D₀ D₁ (p.reference k) (C.mTest L D out false) (C.middle L D out) ∧
        ReadDown k J₀ J₁ (base k p) c D₀ D₁ (J₀.A.mid J₀.i).longer (J₁.A.mid J₁.i).longer (p.reference k)
          (C.mTest L D out false) (C.mTest L D out true) (C.middle L D out)

/-- The arcs of the protected chord after the departure `u` whose record lies in `Z`. -/
def protArcs (k : ℝ) (p : Profile) (J₀ J₁ : Junction) (c : Side → Curve) (D₀ D₁ : ℝ) (Z : Set Curve)
    (u : Curve) : Set Curve :=
  {μ | ∃ m, (xm k J₀ (base k p) c D₀ D₁ u).Arc J₀ J₁ .free m ∧ m.Prefix μ ∧
    (zoomEnd J₀.e (-(h₀ J₀ D₀)) ((box₀ J₀).box.crossing u)).join m ∈ Z}

/-- The arcs of the redrawn chord after the departure `u` whose record lies in `Z`. -/
def redrawArcs (k : ℝ) (p : Profile) (J₀ J₁ : Junction) (w : Walks) (D₀ D₁ : ℝ) (Z : Set Curve)
    (u : Curve) : Set Curve :=
  {μ | ∃ m, (xm k J₀ (redrawData k p (shields w)) (flanks w) D₀ D₁ u).Arc J₀ J₁ .redraw m ∧ m.Prefix μ ∧
    (zoomEnd J₀.e (-(h₀ J₀ D₀)) ((box₀ J₀).box.crossing u)).join m ∈ Z}

/-- The comparison of the two chords after departures with the same crossing, for one copy: for almost
every departure `u'` of the redrawn chord there is a departure `u` of the protected chord, taken from a
given set of full measure, with the same crossing, such that a set of records of the tube test which the
protected chord does not charge after `u` is not charged by the redrawn chord after `u'`. -/
def Compare (k : ℝ) (p : Profile) (L : ℝ) {A : Scheme} (C : Copy A) (D : ℝ) (out : Bool)
    (J₀ J₁ : Junction) (c : Side → Curve) (D₀ D₁ : ℝ) : Prop :=
  ∀ w ∈ C.wTest p L D, ∀ G : Set Curve, (∀ᵐ u ∂fr k J₀ (base k p) D₀, u ∈ G) →
    ∀ Z : Set Curve, MeasurableSet Z → Z ⊆ C.middle L D out '' C.mTest L D out false →
      ∀ᵐ u' ∂fr k J₀ (redrawData k p (shields w)) D₀, (box₀ J₀).box.crossing u' ∈ (box₀ J₀).K →
        ∃ u ∈ G, (box₀ J₀).box.crossing u = (box₀ J₀).box.crossing u' ∧
          ((sd k J₀ (base k p) D₀ u).law k (protArcs k p J₀ J₁ c D₀ D₁ Z u) = 0 →
            (sd k J₀ (redrawData k p (shields w)) D₀ u').law k (redrawArcs k p J₀ J₁ w D₀ D₁ Z u') = 0)

/-- PART, not proved: `Compare` for large heights, when both chords are admissible at the two cuts. -/
def ChordCompare (k : ℝ) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Admissible0 p L A → ∀ J₀ J₁ : Junction,
    MidChord.Ends J₀ J₁ → J₀.e = .bottom → J₁.e = .top → J₀.p = p → J₀.L = L → J₀.A = A .bottom → J₁.A = A .top →
    ∃ Dmin : ℝ, ∀ C : Copy A, C.compatible → ∀ D : ℝ, p.clearEnds (D - 40*L) → ∀ out, ∀ D₀ D₁ : ℝ,
      Dmin ≤ D₀ → Dmin ≤ D₁ →
      C.label out .bottom = J₀.A.mid J₀.i → C.label out .top = J₁.A.mid J₁.i →
      C.height L D out .bottom = h₀ J₀ D₀ → C.height L D out .top = h₁ J₁ D₁ →
      ∀ (c : Side → Curve) (r₀ r₁ : Side → ℝ) (ρ : Side → Sph → ℝ) (N₀ : ℕ) (B₀ : ℝ),
        ChordAt k J₀ J₁ (base k p) c D₀ D₁ r₀ r₁ ρ N₀ B₀ → Compare k p L C D out J₀ J₁ c D₀ D₁

/-- One chord as a stroke through the two boxes `F` (departure) and `G` (arrival), with the data
which the single transition asks for. -/
structure Half (F : BoxData) (k : ℝ) where
  G : BoxData
  N : ℕ
  n : ℕ
  B : ℝ
  δ : ℝ
  H : ℝ
  r : Side → ℝ
  r' : Side → ℝ
  T : Stroke n
  B_pos : 0 < B
  δ_pos : 0 < δ
  H_pos : 0 < H
  r_gt : ∀ s, -2 < r s
  r'_gt : ∀ s, -2 < r' s
  F_valid : IGBlueprint.Lib.N11_4R.boxValid F N H
  G_valid : IGBlueprint.Lib.N11_4R.boxValid G N H
  F_far : F.fixed.launch ∈ F.box.F '' {z ∈ EndBox.frame | 2 < z.re}
  G_far : G.fixed.launch ∈ G.box.F '' {z ∈ EndBox.frame | 2 < z.re}
  valid : T.ValidW F G k r r' N B δ H

/-- The single transition, as absolute continuity: from above everywhere, from below where there is
room. -/
theorem Half.bounds {F : BoxData} {k : ℝ} (h1 : N11_1W) (h3 : R.N11_3WR) (hk : ordinary k) (X : Half F k) :
    X.T.law F k ≪ X.T.reference F k ∧
      ∀ Z : Set (Curve × Curve), MeasurableSet Z → X.T.Supported F X.G k X.r X.r' X.δ Z →
        (X.T.reference F k).restrict Z ≪ X.T.law F k := by
  obtain ⟨M, _, h⟩ := R.single_transitionW h1 h3 k X.δ X.B X.H hk X.δ_pos X.B_pos X.H_pos X.N X.n
    X.r X.r' X.r_gt X.r'_gt F X.G X.F_valid X.G_valid X.F_far X.G_far
  obtain ⟨_, up, low⟩ := h X.T X.valid
  exact ⟨Measure.absolutelyContinuous_of_le_smul up,
    fun Z hZ hr => Measure.absolutelyContinuous_of_le_smul (low Z hZ hr)⟩

/-- The two laws of a valid comparison have the same null sets. -/
theorem cmp_ac (h1 : N11_1W) {k δ B : ℝ} (hk : ordinary k) (hδ : 0 < δ) (hB : 0 < B) (n N : ℕ)
    (C : Comparison n) (hC : Comparison.validW C N B δ) :
    C.law k false ≪ C.law k true ∧ C.law k true ≪ C.law k false := by
  obtain ⟨M, g, ok, _, _, hcmp, _⟩ := h1 k δ B hk hδ hB n N
  obtain ⟨hlog, _, _, hok, hbd⟩ := hcmp C hC
  have key := fun (S : Set _) (hS : MeasurableSet S) =>
    lintegral_weight_bounds (M := M) hlog (hok.mono fun x hx => hbd x hx) (S.indicator 1)
      (measurable_one.indicator hS)
  constructor
  · refine Measure.AbsolutelyContinuous.mk fun S hS h0 => ?_
    have b := (key S hS).2
    rw [lintegral_indicator_one hS, lintegral_indicator_one hS, h0] at b
    have := le_antisymm b bot_le
    exact (mul_eq_zero.1 this).resolve_left (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  · refine Measure.AbsolutelyContinuous.mk fun S hS h0 => ?_
    have b := (key S hS).1
    rw [lintegral_indicator_one hS, lintegral_indicator_one hS, h0, mul_zero] at b
    exact le_antisymm b bot_le

/-- The protected side: a set of records of the redrawn stroke which the protected chord does not charge
on the test is not charged by the protected chord after almost any departure. -/
theorem protected_null {k : ℝ} (hk : ordinary k) {p : Profile} (hgood : (base k p).good)
    (hlegal : (p.protectedWord k).legal) (hdep : DepartureStmt) (harr : ArrivalLocalStmt) (hmid : MiddleStmt)
    (h1 : N11_1W) (h3 : R.N11_3WR) {L : ℝ} {A : Scheme} {w : Walks} {E E' : Set Curve} {Rc : Curve → Curve}
    (X : XData k p L A w E Rc) {c : Side → Curve} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}
    (hr₀ : ∀ s, -2 < r₀ s) (hr₁ : ∀ s, -2 < r₁ s) (hρ : ∀ s, Measurable (ρ s))
    (Sx : ChordAt k X.J₀ X.J₁ (base k p) c X.D₀ X.D₁ r₀ r₁ ρ N₀ B₀) (mE : MeasurableSet E)
    (up : ReadUp k X.J₀ X.J₁ (base k p) c X.D₀ X.D₁ (p.reference k) E Rc)
    (down : ReadDown k X.J₀ X.J₁ (base k p) c X.D₀ X.D₁ (X.J₀.A.mid X.J₀.i).longer
      (X.J₁.A.mid X.J₁.i).longer (p.reference k) E E' Rc)
    (sub : E' ⊆ E) (Z : Set Curve) (mZ : MeasurableSet Z) (hZ : Z ⊆ X.Rec)
    (hnull : p.reference k (E ∩ Rc ⁻¹' Z) = 0) :
    ∀ᵐ u ∂fr k X.J₀ (base k p) X.D₀, (box₀ X.J₀).box.crossing u ∈ (box₀ X.J₀).K →
      (sd k X.J₀ (base k p) X.D₀ u).law k (protArcs k p X.J₀ X.J₁ c X.D₀ X.D₁ Z u) = 0 := by
  have Jok₀ := X.ok₀
  have Jok₁ := X.ok₁
  -- the three statements at these junctions
  obtain ⟨N1, B1, δ1, H1, hB1, hδ1, hH1, hF1, hdep1⟩ := hdep X.J₀ Jok₀ .free trivial X.used_mid₀ r₀ hr₀ N₀ B₀
  obtain ⟨N2, B2, δ2, H2, hB2, hδ2, hH2, hF2, alt₂, place₂, _, harr2⟩ :=
    harr X.J₁ Jok₁ .free trivial X.used_mid₁ r₁ hr₁ N₀ B₀
  obtain ⟨N3, B3, δ3, hB3, hδ3, Cm, alt₃, place₃, _, hker, hval, _⟩ :=
    hmid X.J₀ X.J₁ X.ends .free trivial trivial r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀
  set N : ℕ := N1 + N2 + N3 + (X.J₀.A.mid X.J₀.i).longer.n + (X.J₁.A.mid X.J₁.i).longer.n with hN
  set B : ℝ := B1 + B2 + B3 with hB
  set H : ℝ := H1 + H2 with hH
  set δ : ℝ := min δ1 (min δ2 δ3) with hδd
  have hδ : 0 < δ := lt_min hδ1 (lt_min hδ2 hδ3)
  have Bpos : 0 < B := by linarith
  have Hpos : 0 < H := by linarith
  have n1 : N1 ≤ N := by omega
  have n2 : N2 ≤ N := by omega
  have n3 : N3 ≤ N := by omega
  have b1 : B1 ≤ B := by linarith
  have b2 : B2 ≤ B := by linarith
  have b3 : B3 ≤ B := by linarith
  have d1 : δ ≤ δ1 := min_le_left _ _
  have d2 : δ ≤ δ2 := (min_le_right _ _).trans (min_le_left _ _)
  have d3 : δ ≤ δ3 := (min_le_right _ _).trans (min_le_right _ _)
  have e1 : H1 ≤ H := by linarith
  have e2 : H2 ≤ H := by linarith
  have bF : BoxOK (box₀ X.J₀) N H := ⟨boxValid_monoR n1 e1 hF1, X.far₀⟩
  have bG : BoxOK (box₁ X.J₁) N H := ⟨boxValid_monoR n2 e2 hF2, X.far₁⟩
  have nar₀ : Narrower (box₀ X.J₀) (X.J₀.A.mid X.J₀.i).longer N :=
    ⟨X.narrow₀.valid, by omega, X.narrow₀.follows⟩
  have nar₁ : Narrower (box₁ X.J₁) (X.J₁.A.mid X.J₁.i).longer N :=
    ⟨X.narrow₁.valid, by omega, X.narrow₁.follows⟩
  obtain ⟨Ac, hAc, hAd, -, hopen⟩ := hdep1 ⟨X.D₀, base k p, c⟩ Sx.depart
  obtain ⟨Rm, rdm, physm, Kpm, m1, m2, m3, m4, mx⟩ := hker k hk
  have M : MidFacts k X.J₀ X.J₁ r₀ r₁ ρ N₀ B₀ N B δ Cm Rm rdm physm Kpm :=
    { fin := m1
      meas_rd := m2
      meas_phys := m3
      meas_Kp := m4
      valid := fun y hy => validW_mono n3 b3 d3 (hval y hy).1
      ref := fun y hy => (mx y hy).1
      law := fun y hy => (mx y hy).2.1
      arc := fun y hy => (mx y hy).2.2.1
      pre := fun y hy => (mx y hy).2.2.2.1
      ae := fun y hy => (mx y hy).2.2.2.2.1
      stop := fun y hy => (mx y hy).2.2.2.2.2 }
  have := M.fin
  obtain ⟨T, g, Rec, hsub, hT, hTn, mg, mRec, mW, gdef, Td, TR, supp, lawdown, _⟩ :=
    strokes_of_rec hk hgood hlegal X.bottom Sx bF bG nar₀ nar₁ Ac
      (departureW_mono n1 b1 hδ d1 e1 hAc) hAd
      (fun cr hcr => openRoute_mono d1 (hopen (by simp) X.used₀ cr hcr))
      alt₂ (fun y hy => by
        obtain ⟨A₂, a1, a2, a3, a4, -⟩ := harr2 y hy
        exact ⟨A₂, arrivalW_mono n2 b2 d2 e2 a1, a2, a3, room_mono d2 (a4 (by simp) X.used₁)⟩)
      Cm Rm rdm physm Kpm M (base_law k p) mE up down X.Rec X.mRec X.hRec
  -- the narrowed stroke does not charge the records
  have law0 : (narrowStroke T (X.J₁.A.mid X.J₁.i).longer).law (narrowBox (box₀ X.J₀) (X.J₀.A.mid X.J₀.i).longer) k
      ({q : Curve × Curve | q.1 ∈ (box₀ X.J₀).K ∧ g q ∈ Rec} ∩ g ⁻¹' Z) = 0 :=
    le_antisymm ((lawdown Z mZ).trans (le_of_eq
      (measure_mono_null (inter_subset_inter_left _ sub) hnull))) bot_le
  let Y : Half (narrowBox (box₀ X.J₀) (X.J₀.A.mid X.J₀.i).longer) k :=
    { G := narrowBox (box₁ X.J₁) (X.J₁.A.mid X.J₁.i).longer, N := N, n := 3, B := B, δ := δ, H := H,
      r := r₀, r' := r₁, T := narrowStroke T (X.J₁.A.mid X.J₁.i).longer, B_pos := Bpos, δ_pos := hδ,
      H_pos := Hpos, r_gt := hr₀, r'_gt := hr₁, F_valid := valid_narrow bF.1 nar₀,
      G_valid := valid_narrow bG.1 nar₁, F_far := bF.2, G_far := bG.2, valid := hTn }
  have low := (Y.bounds h1 h3 hk).2 _ mW supp
  have ref0 : (narrowStroke T (X.J₁.A.mid X.J₁.i).longer).reference
      (narrowBox (box₀ X.J₀) (X.J₀.A.mid X.J₀.i).longer) k
      ({q : Curve × Curve | q.1 ∈ (box₀ X.J₀).K ∧ g q ∈ Rec} ∩ g ⁻¹' Z) = 0 := by
    have h := low law0
    rw [Measure.restrict_apply (mW.inter (mZ.preimage mg))] at h
    rwa [inter_eq_left.2 inter_subset_left] at h
  -- the reference of the middle, at almost every crossing
  have mS : MeasurableSet ({q : Curve × Curve | q.1 ∈ (box₀ X.J₀).K ∧ g q ∈ Rec} ∩ g ⁻¹' Z) :=
    mW.inter (mZ.preimage mg)
  have mK : MeasurableSet (box₀ X.J₀).K := bF.1.2.2.2.2.2.2.1.1
  set f : Curve → ℝ≥0∞ := (box₀ X.J₀).K.indicator (fun cr => T.R cr {v | g (cr, v) ∈ Z}) with hf
  have := T.finR
  have mf : Measurable f :=
    (Kernel.measurable_kernel_prodMk_left (mZ.preimage mg)).indicator mK
  have : IsFiniteMeasure ((box₀ X.J₀).base k) := by
    obtain ⟨_, _, _, _, _, hd⟩ := h3 k δ B H hk hδ Bpos Hpos N r₀ hr₀ (box₀ X.J₀) bF.1
      (launch_notMem_w bF.1.1 bF.2)
    exact hd.1
  have f0 : ∫⁻ cr, f cr ∂(box₀ X.J₀).base k = 0 := by
    have e : (narrowStroke T (X.J₁.A.mid X.J₁.i).longer).reference
        (narrowBox (box₀ X.J₀) (X.J₀.A.mid X.J₀.i).longer) k = (box₀ X.J₀).base k ⊗ₘ T.R := rfl
    rw [e, Measure.compProd_apply mS] at ref0
    rw [← ref0]
    refine lintegral_congr fun cr => ?_
    by_cases hcr : cr ∈ (box₀ X.J₀).K
    · rw [hf, indicator_of_mem hcr]
      congr 1
      ext v
      exact ⟨fun h => ⟨⟨hcr, hZ.trans hsub h⟩, h⟩, fun h => h.2⟩
    · rw [hf, indicator_of_notMem hcr]
      symm
      refine measure_mono_null (t := ∅) (fun v hv => ?_) measure_empty
      exact hcr hv.1.1
  -- transfer to the departures of the protected chord
  obtain ⟨_, _, _, _, _, hd⟩ := h3 k δ B H hk hδ Bpos Hpos N r₀ hr₀ (box₀ X.J₀) bF.1
    (launch_notMem_w bF.1.1 bF.2)
  obtain ⟨_, hup, _⟩ := front_boundsW T (box₀ X.J₀) k bF.1.1 hd hT.dep hT.dom
  have efront : T.front (box₀ X.J₀) k = fr k X.J₀ (base k p) X.D₀ := by
    show ((T.d.law k).restrict (box₀ X.J₀).startEvent).map (box₀ X.J₀).box.toW = _
    rw [Td]; rfl
  have mcr : Measurable (box₀ X.J₀).box.crossing := N11_3Fin.meas_crossing bF.1.1
  have f1 : ∫⁻ u, f ((box₀ X.J₀).box.crossing u) ∂fr k X.J₀ (base k p) X.D₀ = 0 := by
    have h := hup f mf
    rw [efront, f0, mul_zero] at h
    exact le_antisymm h bot_le
  rw [lintegral_eq_zero_iff (mf.fun_comp mcr)] at f1
  filter_upwards [f1, Sx.middle] with u hu hm hK
  have ok := hm.1
  have xrec : (xm k X.J₀ (base k p) c X.D₀ X.D₁ u).record X.J₀ .free =
      ((X.D₀, X.D₁), c, (box₀ X.J₀).box.crossing u) := by
    show ((X.D₀, X.D₁), c, (box₀ X.J₀).box.crossing
      (zoomEnd X.J₀.e (h₀ X.J₀ X.D₀) (zoomEnd X.J₀.e (-(h₀ X.J₀ X.D₀)) u))) = _
    rw [zoom_neg_cancel]
  set x := xm k X.J₀ (base k p) c X.D₀ X.D₁ u with hx
  set cr := (box₀ X.J₀).box.crossing u with hcrd
  have hR : T.R cr {v | g (cr, v) ∈ Z} = 0 := by
    have : f cr = 0 := hu
    rwa [hf, indicator_of_mem hK] at this
  have mV : MeasurableSet {v | g (cr, v) ∈ Z} := mZ.preimage (mg.comp measurable_prodMk_left)
  have htrue : (Cm x).law k true {v | g (cr, v) ∈ Z} = 0 := by
    rw [M.ref _ ok, xrec, ← TR cr]; exact hR
  have hfalse : (Cm x).law k false {v | g (cr, v) ∈ Z} = 0 :=
    (cmp_ac h1 hk hδ Bpos 3 N (Cm x) (M.valid _ ok)).1 htrue
  have mrd : Measurable fun m => rdm (x.record X.J₀ .free, m) := M.meas_rd.comp measurable_prodMk_left
  rw [M.law _ ok, Measure.map_apply mrd mV, Measure.restrict_apply (mV.preimage mrd)] at hfalse
  refine measure_mono_null (fun μ hμ => ?_) hfalse
  obtain ⟨m, hArc, hpre, hmZ⟩ := hμ
  obtain ⟨s1, s2⟩ := M.stop _ ok m μ hArc hpre
  obtain ⟨_, a2⟩ := M.arc _ ok m hArc
  refine ⟨?_, s1⟩
  show g (cr, rdm (x.record X.J₀ .free, μ)) ∈ Z
  rw [s2, gdef]
  show (zoomEnd X.J₀.e (-(h₀ X.J₀ X.D₀)) cr).join
    (physm (((X.D₀, X.D₁), c, cr), rdm (x.record X.J₀ .free, m))) ∈ Z
  rw [← xrec, a2]
  exact hmZ

/-- The redrawn side: a set of records which the redrawn chord does not charge after almost any
departure is not charged by the redrawn chord on the test. Only the domain Markov property at the first
hit of `w` and the reading of the middle enter. -/
theorem redrawn_null {k : ℝ} (hk : ordinary k) {p : Profile} {L : ℝ}
    {A : Scheme} {w : Walks} {E : Set Curve} {Rc : Curve → Curve} (X : XData k p L A w E Rc)
    (Z : Set Curve) (mZ : MeasurableSet Z)
    (h0 : ∀ᵐ u ∂fr k X.J₀ (redrawData k p (shields w)) X.D₀, (box₀ X.J₀).box.crossing u ∈ (box₀ X.J₀).K →
      (sd k X.J₀ (redrawData k p (shields w)) X.D₀ u).law k (redrawArcs k p X.J₀ X.J₁ w X.D₀ X.D₁ Z u) = 0) :
    p.redraw k (shields w) (E ∩ Rc ⁻¹' Z) = 0 :=
  (read_up hk X.good X.legal X.launch X.goal X.bottom X.mid X.box₀ok X.box₀K X.arcs₀ X.rd X.phys X.Kp X.reading
    (redrawData_law k p (shields w)) X.up X.mE).2 Z mZ h0

/-- The conclusion for one copy and one choice of walks, from the data of the redrawn stroke, the
reading of the protected chord and the comparison of the two chords. -/
theorem redraw_of_data {k : ℝ} (hk : ordinary k) {p : Profile} (hgood : (base k p).good)
    (hlegal : (p.protectedWord k).legal) (hdep : DepartureStmt) (harr : ArrivalLocalStmt) (hmid : MiddleStmt)
    (h1 : N11_1W) (h3 : R.N11_3WR) {L : ℝ} {A : Scheme} {w : Walks} {E E' : Set Curve} {Rc : Curve → Curve}
    (X : XData k p L A w E Rc) {c : Side → Curve} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}
    (hr₀ : ∀ s, -2 < r₀ s) (hr₁ : ∀ s, -2 < r₁ s) (hρ : ∀ s, Measurable (ρ s))
    (Sx : ChordAt k X.J₀ X.J₁ (base k p) c X.D₀ X.D₁ r₀ r₁ ρ N₀ B₀) (mE : MeasurableSet E)
    (up : ReadUp k X.J₀ X.J₁ (base k p) c X.D₀ X.D₁ (p.reference k) E Rc)
    (down : ReadDown k X.J₀ X.J₁ (base k p) c X.D₀ X.D₁ (X.J₀.A.mid X.J₀.i).longer
      (X.J₁.A.mid X.J₁.i).longer (p.reference k) E E' Rc)
    (sub : E' ⊆ E)
    (cmp : ∀ G : Set Curve, (∀ᵐ u ∂fr k X.J₀ (base k p) X.D₀, u ∈ G) →
      ∀ Z : Set Curve, MeasurableSet Z → Z ⊆ Rc '' E →
      ∀ᵐ u' ∂fr k X.J₀ (redrawData k p (shields w)) X.D₀, (box₀ X.J₀).box.crossing u' ∈ (box₀ X.J₀).K →
        ∃ u ∈ G, (box₀ X.J₀).box.crossing u = (box₀ X.J₀).box.crossing u' ∧
          ((sd k X.J₀ (base k p) X.D₀ u).law k (protArcs k p X.J₀ X.J₁ c X.D₀ X.D₁ Z u) = 0 →
            (sd k X.J₀ (redrawData k p (shields w)) X.D₀ u').law k
              (redrawArcs k p X.J₀ X.J₁ w X.D₀ X.D₁ Z u') = 0))
    (S : Set Curve) (mS : MeasurableSet S) (h0 : p.reference k (E ∩ Rc ⁻¹' S) = 0) :
    p.redraw k (shields w) (E ∩ Rc ⁻¹' S) = 0 := by
  set Z : Set Curve := S ∩ X.Rec with hZdef
  have mZ : MeasurableSet Z := mS.inter X.mRec
  have hZ : Z ⊆ X.Rec := inter_subset_right
  have prot : p.reference k (E ∩ Rc ⁻¹' Z) = 0 :=
    measure_mono_null (inter_subset_inter_right _ (preimage_mono inter_subset_left)) h0
  have G := protected_null hk hgood hlegal hdep harr hmid h1 h3 X hr₀ hr₁ hρ Sx mE up down sub Z mZ hZ prot
  have hZim : Z ⊆ Rc '' E := fun r hr => by
    obtain ⟨x, hx, hxr⟩ := X.hRec r (hZ hr)
    exact ⟨x, hx, hxr⟩
  have red : ∀ᵐ u ∂fr k X.J₀ (redrawData k p (shields w)) X.D₀, (box₀ X.J₀).box.crossing u ∈ (box₀ X.J₀).K →
      (sd k X.J₀ (redrawData k p (shields w)) X.D₀ u).law k
        (redrawArcs k p X.J₀ X.J₁ w X.D₀ X.D₁ Z u) = 0 := by
    have := cmp {u | (box₀ X.J₀).box.crossing u ∈ (box₀ X.J₀).K →
      (sd k X.J₀ (base k p) X.D₀ u).law k (protArcs k p X.J₀ X.J₁ c X.D₀ X.D₁ Z u) = 0} G Z mZ hZim
    filter_upwards [this] with u' hu' hK
    obtain ⟨u, hu, e, imp⟩ := hu' hK
    have hu0 : (box₀ X.J₀).box.crossing u ∈ (box₀ X.J₀).K →
        (sd k X.J₀ (base k p) X.D₀ u).law k (protArcs k p X.J₀ X.J₁ c X.D₀ X.D₁ Z u) = 0 := hu
    exact imp (hu0 (by rw [e]; exact hK))
  have onZ := redrawn_null hk X Z mZ red
  refine measure_mono_null (t := (E ∩ Rc ⁻¹' Z) ∪ (E ∩ Rc ⁻¹' X.Recᶜ)) (fun x hx => ?_)
    (measure_union_null onZ X.hRecN)
  by_cases hr : Rc x ∈ X.Rec
  · exact Or.inl ⟨hx.1, hx.2, hr⟩
  · exact Or.inr ⟨hx.1, hr⟩

/-- `redraw_record` of CompareRoot, with `N11_3WR` for `N11_3W`, from the three frame statements, the
statements on the two chords and their reading, and `ChordCompare`. -/
theorem redraw_record_of_parts (hdep : DepartureStmt) (harr : ArrivalLocalStmt) (hmid : MiddleStmt)
    (h1 : N11_1W) (h3 : R.N11_3WR) (k : ℝ) (hk : ordinary k) (p : Profile) (hp : p.valid) (hw : p.one = none)
    (hP : RedrawPieces k p) (hS : Pieces k p) (hR : ReadPieces0 k p) (hC : ChordCompare k p) :
    ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Admissible0 p L A →
      ∃ D₀ : ℝ, 40*L < D₀ ∧
        ∀ C : Copy A, C.compatible → ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-40*L) → ∀ out,
          ∀ w ∈ C.wTest p L D, ∀ S : Set Curve, MeasurableSet S →
            p.reference k (C.mTest L D out false ∩ C.middle L D out ⁻¹' S) = 0 →
            p.redraw k (shields w) (C.mTest L D out false ∩ C.middle L D out ⁻¹' S) = 0 := by
  obtain ⟨hgood, hlegal, c, r₀, r₁, ρ, N₀, B₀, hr₀, hr₁, hρ, hPL⟩ := hS
  filter_upwards [redrawn_data hk p hp hdep hmid hP, hPL, hR c, hC] with L hX hPL hR hC A hA
  let Q : Copy A → ℝ → Bool → Junction → Junction → ℝ → ℝ → Prop := fun C D out J₀ J₁ D₀ D₁ =>
    MeasurableSet (C.mTest L D out false) ∧
    ReadUp k J₀ J₁ (base k p) c D₀ D₁ (p.reference k) (C.mTest L D out false) (C.middle L D out) ∧
    ReadDown k J₀ J₁ (base k p) c D₀ D₁ (J₀.A.mid J₀.i).longer (J₁.A.mid J₁.i).longer (p.reference k)
      (C.mTest L D out false) (C.mTest L D out true) (C.middle L D out) ∧
    ChordAt k J₀ J₁ (base k p) c D₀ D₁ r₀ r₁ ρ N₀ B₀ ∧ Compare k p L C D out J₀ J₁ c D₀ D₁
  have hQ : Eventual p L A Q := by
    intro J₀ J₁ ends e0 e1 ep eL eA eB
    obtain ⟨D1, hD1⟩ := hPL J₀ J₁ ends e0 e1 ep eL
    obtain ⟨D2, hD2⟩ := hR A hA J₀ J₁ ends e0 e1 ep eL eA eB
    obtain ⟨D3, hD3⟩ := hC A hA J₀ J₁ ends e0 e1 ep eL eA eB
    refine ⟨max D1 (max D2 D3), fun C hc D hcl out Da Db ha hb hDa hDb lb lt htb htt => ?_⟩
    have a1 := (le_max_left _ _).trans ha
    have b1 := (le_max_left _ _).trans hb
    have a2 := ((le_max_left _ _).trans (le_max_right _ _)).trans ha
    have b2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hb
    have a3 := ((le_max_right _ _).trans (le_max_right _ _)).trans ha
    have b3 := ((le_max_right _ _).trans (le_max_right _ _)).trans hb
    have Sx := hD1 Da Db a1 b1 (clearEnds_mono (by linarith) hcl) (clearEnds_mono (by linarith) hcl)
    obtain ⟨up, down⟩ := hD2 C hc D hcl out Da Db a2 b2 lb lt htb htt
    exact ⟨meas_mTest hA C D out, up, down, Sx, hD3 C hc D hcl out Da Db a3 b3 lb lt htb htt c r₀ r₁ ρ N₀ B₀ Sx⟩
  obtain ⟨D₀, hD, h⟩ := hX A hA Q hQ
  refine ⟨D₀, hD, fun C hc D hD' hcl out w hwt S mS h0 => ?_⟩
  by_cases hne : (C.mTest L D out false).Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, Set.empty_inter, measure_empty]
  obtain ⟨X, mE, up, down, Sx, cmp⟩ := h C hc D hD' hcl out hne w hwt
  have sub : C.mTest L D out true ⊆ C.mTest L D out false := by
    intro x hx
    refine ⟨hx.1, fun e => ?_⟩
    have huse : ∀ c, (C.label out e).uses e true c → (C.label out e).uses e false c :=
      (((hA.1 e).1 _).2.2.2.2.2.2 rfl).2.2.2
    exact huse _ (hx.2 e)
  exact redraw_of_data hk hgood hlegal hdep harr hmid h1 h3 X hr₀ hr₁ hρ Sx mE up down sub
    (fun G hG Z mZ hZ => cmp w hwt G hG Z mZ hZ) S mS h0

end IGBlueprint.Root11_4Redraw
end

section
/-!
# 11.4, the redrawn middle through the protected chord whose past is the redrawn departure

For a departure `u` of the redrawn chord let `y` be the chord with the walls of the protected chord whose past is `u`:
word `segWord` of the protected word along the path, chart `segChart` of the path.  `y` and the protected chord after a
departure with the same crossing have the same record, so `MiddleStmt` compares their middles in one step.  Then `y` and
the redrawn chord after `u` have the same past and differ only in the walls: `WallChange`.

PROVED here: `compare_of_parts`, the comparison of the two middles, from the statements below.
NOT proved (each is a named statement): `PastOkStmt`, `WallChangeStmt`, `CrossingLiftStmt` (the words of `past_ok`,
`wall_change`, `crossing_lift` of the handed-over file).
`WallChange` is stated at the data of this chain (the set is `redrawArcs`), not for two general chords.
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.R11w.Wall

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4Protected
open IGBlueprint.Lib.N11_4Gate IGBlueprint.Lib.N11_4ProtectedStroke IGBlueprint.Lib.StrongMarkov
open IGBlueprint.R11w.Redrawn IGBlueprint.R11w.Rec IGBlueprint.Root11_4Redraw

/-- The redrawn departure `u`, taken from the box coordinates back to the coordinates of the chords. -/
def pastPath (J₀ : Junction) (D₀ : ℝ) (u : Curve) : Curve := zoomEnd J₀.e (-(h₀ J₀ D₀)) u

/-- The chord `y`: walls `c` of the protected chord, past the redrawn departure `u`. -/
def pastChord (k : ℝ) (p : Profile) (J₀ : Junction) (c : Side → Curve) (D₀ D₁ : ℝ) (u : Curve) : MidChord :=
  ⟨D₀, D₁, ⟨segWord (p.protectedWord k) (pastPath J₀ D₀ u), segChart (pastPath J₀ D₀ u)⟩, c, pastPath J₀ D₀ u⟩

/-- `y` is admissible for almost every departure of the redrawn chord, and an arc of the redrawn chord is an arc of
`y`. -/
def PastOK (k : ℝ) (p : Profile) (J₀ J₁ : Junction) (w : Walks) (c : Side → Curve) (D₀ D₁ : ℝ)
    (r₀ r₁ : Side → ℝ) (ρ : Side → Sph → ℝ) (N₀ : ℕ) (B₀ : ℝ) : Prop :=
  ∀ᵐ u ∂fr k J₀ (redrawData k p (shields w)) D₀, (box₀ J₀).box.crossing u ∈ (box₀ J₀).K →
    (pastChord k p J₀ c D₀ D₁ u).OK J₀ J₁ .free r₀ r₁ ρ N₀ B₀ ∧
    ∀ m, (xm k J₀ (redrawData k p (shields w)) (flanks w) D₀ D₁ u).Arc J₀ J₁ .redraw m →
      (pastChord k p J₀ c D₀ D₁ u).Arc J₀ J₁ .free m

/-- After the same departure, a set of records which `y` does not charge is not charged by the redrawn chord: the two
have the same past and differ in the walls. -/
def WallChange (k : ℝ) (p : Profile) (J₀ J₁ : Junction) (w : Walks) (c : Side → Curve) (D₀ D₁ : ℝ) : Prop :=
  ∀ᵐ u ∂fr k J₀ (redrawData k p (shields w)) D₀, (box₀ J₀).box.crossing u ∈ (box₀ J₀).K →
    ∀ Z : Set Curve, MeasurableSet Z →
      (pastChord k p J₀ c D₀ D₁ u).d.law k (redrawArcs k p J₀ J₁ w D₀ D₁ Z u) = 0 →
      (sd k J₀ (redrawData k p (shields w)) D₀ u).law k (redrawArcs k p J₀ J₁ w D₀ D₁ Z u) = 0

/-- The crossings of the redrawn chord are crossings of protected departures, taken from any set of full measure. -/
def CrossingLift (k : ℝ) (p : Profile) (J₀ : Junction) (w : Walks) (D₀ : ℝ) : Prop :=
  ∀ G : Set Curve, (∀ᵐ u ∂fr k J₀ (base k p) D₀, u ∈ G) →
    ∀ᵐ u' ∂fr k J₀ (redrawData k p (shields w)) D₀, (box₀ J₀).box.crossing u' ∈ (box₀ J₀).K →
      ∃ u ∈ G, (box₀ J₀).box.crossing u = (box₀ J₀).box.crossing u'

/-- The statements of one copy at large heights: `Q` holds for every pair of shields of the test. -/
def ForShields (p : Profile) (L : ℝ) (A : Scheme) (J₀ J₁ : Junction) (D₀ D₁ : ℝ) (Q : Walks → Prop) : Prop :=
  ∀ C : Copy A, C.compatible → ∀ D : ℝ, p.clearEnds (D - 40*L) → ∀ out,
    C.label out .bottom = J₀.A.mid J₀.i → C.label out .top = J₁.A.mid J₁.i →
    C.height L D out .bottom = h₀ J₀ D₀ → C.height L D out .top = h₁ J₁ D₁ → ∀ w ∈ C.wTest p L D, Q w

/-- `Pieces`, with the chord `y` admissible for the same constants. -/
def PastPieces (k : ℝ) (p : Profile) : Prop :=
  (base k p).good ∧ (p.protectedWord k).legal ∧
  ∃ (c : Side → Curve) (r₀ r₁ : Side → ℝ) (ρ : Side → Sph → ℝ) (N₀ : ℕ) (B₀ : ℝ),
    (∀ s, -2 < r₀ s) ∧ (∀ s, -2 < r₁ s) ∧ (∀ s, Measurable (ρ s)) ∧
    ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Admissible0 p L A → ∀ J₀ J₁ : Junction,
      MidChord.Ends J₀ J₁ → J₀.e = .bottom → J₁.e = .top → J₀.p = p → J₀.L = L → J₀.A = A .bottom → J₁.A = A .top →
      ∃ Dmin : ℝ, ∀ D₀ D₁ : ℝ, Dmin ≤ D₀ → Dmin ≤ D₁ → p.clearEnds (D₀ - 40*L) → p.clearEnds (D₁ - 40*L) →
        ChordAt k J₀ J₁ (base k p) c D₀ D₁ r₀ r₁ ρ N₀ B₀ ∧
        ForShields p L A J₀ J₁ D₀ D₁ (fun w => PastOK k p J₀ J₁ w c D₀ D₁ r₀ r₁ ρ N₀ B₀)

/-- NOT PROVED: `y` is admissible. -/
def PastOkStmt : Prop :=
  ∀ {k : ℝ} (hk : ordinary k) {p : Profile} (hp : p.valid) (hw : p.one = none) (hS : Pieces k p),
    PastPieces k p

/-- NOT PROVED: the change of walls (11.1 with one gate, on an exhaustion by tubes). -/
def WallChangeStmt : Prop :=
  ∀ (h1 : N11_1W) {k : ℝ} (hk : ordinary k) {p : Profile} (hp : p.valid) (hw : p.one = none),
    ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Admissible0 p L A → ∀ J₀ J₁ : Junction,
      MidChord.Ends J₀ J₁ → J₀.e = .bottom → J₁.e = .top → J₀.p = p → J₀.L = L → J₀.A = A .bottom → J₁.A = A .top →
      ∃ Dmin : ℝ, ∀ D₀ D₁ : ℝ, Dmin ≤ D₀ → Dmin ≤ D₁ →
        ForShields p L A J₀ J₁ D₀ D₁ (fun w => ∀ c, WallChange k p J₀ J₁ w c D₀ D₁)

/-- NOT PROVED: the law of the crossing of the redrawn departure is absolutely continuous with respect to the
protected one (11.3 `restores`, `DepartureStmt` at `redraw`). -/
def CrossingLiftStmt : Prop :=
  ∀ (hdep : DepartureStmt) {k : ℝ} (hk : ordinary k) {p : Profile} (hp : p.valid)
    (hw : p.one = none),
    ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Admissible0 p L A → ∀ J₀ J₁ : Junction,
      MidChord.Ends J₀ J₁ → J₀.e = .bottom → J₁.e = .top → J₀.p = p → J₀.L = L → J₀.A = A .bottom → J₁.A = A .top →
      ∃ Dmin : ℝ, ∀ D₀ D₁ : ℝ, Dmin ≤ D₀ → Dmin ≤ D₁ →
        ForShields p L A J₀ J₁ D₀ D₁ (fun w => CrossingLift k p J₀ w D₀)

/-- PROVED: the comparison of the two middles, from `MiddleStmt` at `y`, `WallChange` and the crossings. -/
theorem compare_of_parts (h1 : N11_1W) (hmid : MiddleStmt) {k : ℝ} (hk : ordinary k) {p : Profile}
    {J₀ J₁ : Junction} (ends : MidChord.Ends J₀ J₁) {w : Walks} {c : Side → Curve} {D₀ D₁ : ℝ}
    {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}
    (hr₀ : ∀ s, -2 < r₀ s) (hr₁ : ∀ s, -2 < r₁ s) (hρ : ∀ s, Measurable (ρ s))
    (Sx : ChordAt k J₀ J₁ (base k p) c D₀ D₁ r₀ r₁ ρ N₀ B₀)
    (py : PastOK k p J₀ J₁ w c D₀ D₁ r₀ r₁ ρ N₀ B₀) (lift : CrossingLift k p J₀ w D₀)
    (wc : WallChange k p J₀ J₁ w c D₀ D₁) :
    ∀ G : Set Curve, (∀ᵐ u ∂fr k J₀ (base k p) D₀, u ∈ G) → ∀ Z : Set Curve, MeasurableSet Z →
      ∀ᵐ u' ∂fr k J₀ (redrawData k p (shields w)) D₀, (box₀ J₀).box.crossing u' ∈ (box₀ J₀).K →
        ∃ u ∈ G, (box₀ J₀).box.crossing u = (box₀ J₀).box.crossing u' ∧
          ((sd k J₀ (base k p) D₀ u).law k (protArcs k p J₀ J₁ c D₀ D₁ Z u) = 0 →
            (sd k J₀ (redrawData k p (shields w)) D₀ u').law k (redrawArcs k p J₀ J₁ w D₀ D₁ Z u') = 0) := by
  intro G hG Z mZ
  obtain ⟨N3, B3, δ3, hB3, hδ3, Cm, alt₃, place₃, _, hker, hval, _⟩ :=
    hmid J₀ J₁ ends .free trivial trivial r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀
  obtain ⟨Rm, rdm, physm, Kpm, _, m1, m2, _, mx⟩ := hker k hk
  have hG' : ∀ᵐ u ∂fr k J₀ (base k p) D₀,
      u ∈ G ∩ {u | (xm k J₀ (base k p) c D₀ D₁ u).OK J₀ J₁ .free r₀ r₁ ρ N₀ B₀} := by
    filter_upwards [hG, Sx.middle] with u a b
    exact ⟨a, b.1⟩
  filter_upwards [lift _ hG', py, wc] with u' hlift hy hwc hK
  obtain ⟨u, ⟨huG, hux⟩, e⟩ := hlift hK
  have ux : (xm k J₀ (base k p) c D₀ D₁ u).OK J₀ J₁ .free r₀ r₁ ρ N₀ B₀ := hux
  obtain ⟨oky, incl⟩ := hy hK
  refine ⟨u, huG, e, fun h0 => hwc hK Z mZ ?_⟩
  set x := xm k J₀ (base k p) c D₀ D₁ u with hx
  set y := pastChord k p J₀ c D₀ D₁ u' with hydef
  set cr := (box₀ J₀).box.crossing u' with hcr
  set z : (ℝ × ℝ) × Key := ((D₀, D₁), c, cr) with hz
  have xrec : x.record J₀ .free = z := by
    show ((D₀, D₁), c, (box₀ J₀).box.crossing (zoomEnd J₀.e (h₀ J₀ D₀) (zoomEnd J₀.e (-(h₀ J₀ D₀)) u))) = _
    rw [zoom_neg_cancel, e]
  have yrec : y.record J₀ .free = z := by
    show ((D₀, D₁), c, (box₀ J₀).box.crossing (zoomEnd J₀.e (h₀ J₀ D₀) (zoomEnd J₀.e (-(h₀ J₀ D₀)) u'))) = _
    rw [zoom_neg_cancel]
  set V : Set Curve := {v | (zoomEnd J₀.e (-(h₀ J₀ D₀)) cr).join (physm (z, v)) ∈ Z} with hV
  have mV : MeasurableSet V :=
    mZ.preimage (CurveMeas.measurable_join.comp (measurable_const.prodMk (m2.comp measurable_prodMk_left)))
  have mrd : Measurable fun m => rdm (z, m) := m1.comp measurable_prodMk_left
  obtain ⟨_, xlaw, xarc, xpre, xae, _⟩ := mx x ux
  obtain ⟨ytrue, ylaw, yarc, _, _, ystop⟩ := mx y oky
  obtain ⟨xtrue, _⟩ := mx x ux
  rw [xrec] at xlaw xarc xpre xae xtrue
  rw [yrec] at ylaw yarc ystop ytrue
  have xfalse : (Cm x).law k false V = 0 := by
    rw [xlaw, Measure.map_apply mrd mV, Measure.restrict_apply (mV.preimage mrd), measure_eq_zero_iff_ae_notMem]
    have h0' : ∀ᵐ μ ∂(x.d.law k), μ ∉ protArcs k p J₀ J₁ c D₀ D₁ Z u := measure_eq_zero_iff_ae_notMem.1 h0
    filter_upwards [xae, h0'] with μ harc hnot hμ
    obtain ⟨hμV, hμK⟩ := hμ
    refine hnot ⟨physm (z, rdm (z, μ)), harc hμK, xpre μ hμK, ?_⟩
    show (zoomEnd J₀.e (-(h₀ J₀ D₀)) ((box₀ J₀).box.crossing u)).join (physm (z, rdm (z, μ))) ∈ Z
    rw [e]
    exact hμV
  have xt : (Cm x).law k true V = 0 := (cmp_ac h1 hk hδ3 hB3 3 N3 (Cm x) (hval x ux).1).2 xfalse
  have yt : (Cm y).law k true V = 0 := by
    rw [ytrue, ← xtrue]; exact xt
  have yfalse : (Cm y).law k false V = 0 := (cmp_ac h1 hk hδ3 hB3 3 N3 (Cm y) (hval y oky).1).1 yt
  rw [ylaw] at yfalse
  have ynull : (y.d.law k).restrict {m | (z, m) ∈ Kpm} ((fun m => rdm (z, m)) ⁻¹' V) = 0 :=
    le_antisymm (le_trans (Measure.le_map_apply mrd.aemeasurable V) yfalse.le) bot_le
  rw [Measure.restrict_apply (mV.preimage mrd)] at ynull
  refine measure_mono_null (fun μ hμ => ?_) ynull
  obtain ⟨m, hArc, hpre, hmZ⟩ := hμ
  have ya : y.Arc J₀ J₁ .free m := incl m hArc
  obtain ⟨s1, s2⟩ := ystop m μ ya hpre
  obtain ⟨_, a2⟩ := yarc m ya
  refine ⟨?_, s1⟩
  show (zoomEnd J₀.e (-(h₀ J₀ D₀)) cr).join (physm (z, rdm (z, μ))) ∈ Z
  rw [s2, a2]
  exact hmZ

end IGBlueprint.R11w.Wall
end
