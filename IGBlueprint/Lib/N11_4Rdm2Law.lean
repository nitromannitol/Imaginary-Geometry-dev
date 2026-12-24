import IGBlueprint.Lib.N11_4Rdm2DefsA
import IGBlueprint.Lib.N11_4Rdm2Fam
import IGBlueprint.Lib.N11_4Rdm2Trm
import IGBlueprint.Lib.N11_4Rdm2Msr
import IGBlueprint.Lib.N11_4RdjLaw
import IGBlueprint.Lib.CurveMapCongr

/-! # Node 11.4: the middle of the redrawn chord at one pair of junctions

`Mid3`: what `MiddleTrimAt .redraw` gives for the constants of the redrawn chord. `family`: over the states these comparisons are a Borel
family with laws which are kernels. `midLaw_eq`: the law of the arc is the image of the law of 11.1. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4ProtectedStroke
open IGBlueprint.R11w IGBlueprint.R11w.Redrawn IGBlueprint.R11w.Wall IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdl
open IGBlueprint.Lib.N11_4Rgd (mcd)

/-- The middle chord with the constants of the redrawn chord. -/
def OkX (k : ℝ) (p : Profile) (J₀ J₁ : Junction) (x : MidChord) : Prop :=
  x.OK J₀ J₁ .redraw (rdW k p) (rdW k p) (fun s _ => rdW k p s) 1 (|p.redrawWeight k .left| + |p.redrawWeight k .right|)

/-- The conclusion of `MiddleTrimAt .redraw`, for one `k`. -/
structure Mid3 (k : ℝ) (p : Profile) (J₀ J₁ : Junction) where
  N : ℕ
  B : ℝ
  δ : ℝ
  H : ℝ
  C : MidChord → Comparison 3
  alt : (ℝ × ℝ) × Key → ChordData
  place : (ℝ × ℝ) × Key × Key → Fin 3 → ℂ → Sph
  φ : (ℝ × ℝ) × Key → SphereMap
  pic : (ℝ × ℝ) × Key → Fin 3 → ℂ → Sph
  R : Kernel ((ℝ × ℝ) × Key) Curve
  rd : ((ℝ × ℝ) × Key) × Curve → Curve
  phys : ((ℝ × ℝ) × Key) × Curve → Curve
  Kp : Set (((ℝ × ℝ) × Key) × Curve)
  hB : 0 < B
  hδ : 0 < δ
  mAlt : Measurable alt
  mF : Measurable fun q : ((ℝ × ℝ) × Key) × Sph => (alt q.1).f q.2
  mPhi : Measurable fun q : ((ℝ × ℝ) × Key) × Sph => φ q.1 q.2
  mPic : ∀ i, Measurable fun q : ((ℝ × ℝ) × Key) × ℂ => pic q.1 i q.2
  finR : IsFiniteKernel R
  mRd : Measurable rd
  mPhys : Measurable phys
  mKp : MeasurableSet Kp
  image : ∀ x, OkX k p J₀ J₁ x → ∀ e : Curve, e.trace ⊆ closure half →
    phys (trim J₀ J₁ .redraw x, e) = e.map (φ (trim J₀ J₁ .redraw x))
  law₁ : ∀ x, OkX k p J₀ J₁ x → (C x).law k true = R (trim J₀ J₁ .redraw x)
  law₀ : ∀ x, OkX k p J₀ J₁ x → (C x).law k false =
    ((x.d.law k).restrict {m | (trim J₀ J₁ .redraw x, m) ∈ Kp}).map fun m => rd (trim J₀ J₁ .redraw x, m)
  pre : ∀ x, OkX k p J₀ J₁ x → ∀ m, (trim J₀ J₁ .redraw x, m) ∈ Kp →
    (phys (trim J₀ J₁ .redraw x, rd (trim J₀ J₁ .redraw x, m))).Prefix m
  isArc : ∀ x, OkX k p J₀ J₁ x → ∀ᵐ m ∂x.d.law k, (trim J₀ J₁ .redraw x, m) ∈ Kp →
    x.Arc J₀ J₁ .redraw (phys (trim J₀ J₁ .redraw x, rd (trim J₀ J₁ .redraw x, m)))
  stop : ∀ x, OkX k p J₀ J₁ x → ∀ m c, x.Arc J₀ J₁ .redraw m → m.Prefix c →
    (trim J₀ J₁ .redraw x, c) ∈ Kp ∧ rd (trim J₀ J₁ .redraw x, c) = rd (trim J₀ J₁ .redraw x, m)
  valid : ∀ x, OkX k p J₀ J₁ x → Comparison.validW (C x) N B δ
  d₀ : ∀ x, OkX k p J₀ J₁ x → (C x).before.d = x.d
  d₁ : ∀ x, OkX k p J₀ J₁ x → (C x).alt.d = alt (trim J₀ J₁ .redraw x)
  gKey : ∀ x, OkX k p J₀ J₁ x → ∀ i, EqOn ((C x).before.place i) (place (x.key J₀ J₁ .redraw) i) withRails
  gPic : ∀ x, OkX k p J₀ J₁ x → ∀ i, EqOn ((C x).before.place i) (pic (trim J₀ J₁ .redraw x) i) withRails
  gLev : ∀ x, OkX k p J₀ J₁ x → ∀ i, |level ((C x).before.place i rCenter) - J₀.e.sign * x.D₀| ≤ H ∨
    |level ((C x).before.place i rCenter) - J₁.e.sign * x.D₁| ≤ H
  common : ∀ x, OkX k p J₀ J₁ x → EqOn (x.d.f ∘ (C x).before.core) (φ (trim J₀ J₁ .redraw x)) (closure half)
  loc : ∀ x y, OkX k p J₀ J₁ x → OkX k p J₀ J₁ y → x.key J₀ J₁ .redraw = y.key J₀ J₁ .redraw →
    (∀ Z : Region, x.d.agrees y.d Z → (C x).alt.d.agrees (C y).alt.d Z) ∧
    ∀ J ∈ ({J₀, J₁} : Set Junction), ∀ a : ℝ, (∀ s, OrderedMatch (J.e.near a) (x.c s) (y.c s)) →
      InOrder (C x).alt.d (C y).alt.d (J.e.near a)

attribute [instance] Mid3.finR

variable {k : ℝ} {p : Profile} {J₀ J₁ : Junction}

/-- `MiddleTrimAt .redraw` as data. -/
theorem exists_mid3 (h : MiddleTrimAt .redraw) (hk : ordinary k) (hp : p.valid) (E : MidChord.Ends J₀ J₁) : Nonempty (Mid3 k p J₀ J₁) := by
  have gt : ∀ s, -2 < rdW k p s := fun s => by cases s <;> exact Crl.redrawWeight_gt hk hp _
  obtain ⟨N, B, δ, H, hB, hδ, C, alt, place, φ, pic, h1, h2, h3, h4, h5, h6, h7⟩ :=
    h J₀ J₁ E trivial trivial (rdW k p) (rdW k p) gt gt (fun s _ => rdW k p s) (fun _ => measurable_const) 1
      (|p.redrawWeight k .left| + |p.redrawWeight k .right|)
  obtain ⟨R, rd, phys, Kp, f1, f2, f3, f4, f5⟩ := h5 k hk
  refine ⟨?_⟩
  exact {
    N := N, B := B, δ := δ, H := H, C := C, alt := alt, place := place, φ := φ, pic := pic, R := R, rd := rd, phys := phys, Kp := Kp,
    hB := hB, hδ := hδ, mAlt := h1, mF := h2, mPhi := h3, mPic := h4, finR := f1, mRd := f2, mPhys := f3, mKp := f4,
    law₁ := fun x hx => (f5 x hx).1,
    law₀ := fun x hx => (f5 x hx).2.1,
    image := fun x hx => (f5 x hx).2.2.2.1,
    pre := fun x hx => (f5 x hx).2.2.2.2.1,
    isArc := fun x hx => (f5 x hx).2.2.2.2.2.1,
    stop := fun x hx => (f5 x hx).2.2.2.2.2.2,
    valid := fun x hx => (h6 x hx).1,
    d₀ := fun x hx => (h6 x hx).2.1,
    d₁ := fun x hx => (h6 x hx).2.2.1,
    gKey := fun x hx => (h6 x hx).2.2.2.1,
    gPic := fun x hx => (h6 x hx).2.2.2.2.1,
    gLev := fun x hx => (h6 x hx).2.2.2.2.2.1,
    common := fun x hx => (h6 x hx).2.2.2.2.2.2.1,
    loc := fun x y hx hy => h7 x y hx hy }

/-! ### The law of the arc for one chord -/

section one
variable (Q : Mid3 k p J₀ J₁) {x : MidChord} (hx : OkX k p J₀ J₁ x)

include hx

/-- For almost every record of 11.1 its picture is an arc, and it is the record of its picture. -/
theorem rec_ae (hk : ordinary k) (hA : Ana {m | x.Arc J₀ J₁ .redraw m}) : ∀ᵐ e ∂(Q.C x).law k false,
    x.Arc J₀ J₁ .redraw (Q.phys (trim J₀ J₁ .redraw x, e)) ∧ Q.rd (trim J₀ J₁ .redraw x, Q.phys (trim J₀ J₁ .redraw x, e)) = e := by
  set z := trim J₀ J₁ .redraw x with hz
  have : IsProbabilityMeasure (x.d.law k) := N11_3Fin.law_prob hk hx.good
  have mr : Measurable fun m => Q.rd (z, m) := Q.mRd.comp measurable_prodMk_left
  have mp : Measurable fun e => Q.phys (z, e) := Q.mPhys.comp measurable_prodMk_left
  have mK : MeasurableSet {m | (z, m) ∈ Q.Kp} := measurable_prodMk_left Q.mKp
  rw [Q.law₀ x hx, ← hz]
  refine ae_map_ana (S := {e | x.Arc J₀ J₁ .redraw (Q.phys (z, e)) ∧ Q.rd (z, Q.phys (z, e)) = e}) mr
    ((hA.preimage mp).inter (measurableSet_eq_fun (mr.comp mp) measurable_id).ana) ?_
  rw [ae_restrict_iff' mK]
  filter_upwards [Q.isArc x hx] with m hm hK
  exact ⟨hm hK, ((Q.stop x hx _ m (hm hK) (Q.pre x hx m hK)).2).symm⟩

theorem mid_map (E : MidChord.Ends J₀ J₁) {D₁ : ℝ} (hD : x.D₁ = D₁) :
    ((x.d.law k).restrict {c | ∃ m, x.Arc J₀ J₁ .redraw m ∧ m.Prefix c}).map (arm J₁ D₁) =
      ((Q.C x).law k false).map fun e => Q.phys (trim J₀ J₁ .redraw x, e) := by
  set z := trim J₀ J₁ .redraw x with hz
  have mr : Measurable fun m => Q.rd (z, m) := Q.mRd.comp measurable_prodMk_left
  have mp : Measurable fun e => Q.phys (z, e) := Q.mPhys.comp measurable_prodMk_left
  have mK : MeasurableSet {m | (z, m) ∈ Q.Kp} := measurable_prodMk_left Q.mKp
  rw [Q.law₀ x hx, ← hz, Measure.map_map mp mr]
  have e1 : (x.d.law k).restrict {c | ∃ m, x.Arc J₀ J₁ .redraw m ∧ m.Prefix c} = (x.d.law k).restrict {m | (z, m) ∈ Q.Kp} := by
    refine Measure.restrict_congr_set ?_
    filter_upwards [Q.isArc x hx] with c hc
    exact propext ⟨fun ⟨m, h1, h2⟩ => (Q.stop x hx m c h1 h2).1, fun h => ⟨_, hc h, Q.pre x hx c h⟩⟩
  rw [e1]
  refine Measure.map_congr ((ae_restrict_iff' mK).2 ?_)
  filter_upwards [Q.isArc x hx] with c hc hK
  exact N11_4Rdj.arm_of_arc E.ok₁ hD (hc hK) (Q.pre x hx c hK)

end one

/-! ### The family of the states -/

section fam
variable {A : Scheme} {L D D₀ D₁ : ℝ} {C : Copy A} {V : Set (Rec × Curve)} {W : Rec → Walks}
  {X : Rec × Curve → ChordData}

/-- The trimmed record of a state. -/
def sig (J₀ : Junction) (D₀ D₁ : ℝ) (z : Rec × Curve) : (ℝ × ℝ) × Key := tau D₀ D₁ (z.1.1, (box₀ J₀).box.crossing z.2)

theorem meas_sig (h : (box₀ J₀).box.valid) (D₀ D₁ : ℝ) : Measurable (sig J₀ D₀ D₁) :=
  (meas_tau D₀ D₁).comp ((measurable_fst.comp measurable_fst).prodMk ((N11_3Fin.meas_crossing h).comp measurable_snd))

/-- The arcs see the tip and the region of the chord only. -/
theorem arc_same {w : Walks} {d d' : ChordData} {u m : Curve} (h1 : d.launch = d'.launch) (h2 : d.region = d'.region) :
    (mcd J₀ D₀ D₁ w u d).Arc J₀ J₁ .redraw m ↔ (mcd J₀ D₀ D₁ w u d').Arc J₀ J₁ .redraw m := by
  constructor <;> intro h
  · exact ⟨h.simple, h.start.trans h1, h.inside.trans h2.le, h.finish, h.first, h.central₀, h.central₁, h.crossing₁, h.center₀, h.center₁⟩
  · exact ⟨h.simple, h.start.trans h1.symm, h.inside.trans h2.ge, h.finish, h.first, h.central₀, h.central₁, h.crossing₁, h.center₀,
      h.center₁⟩

theorem StatesA.trim (S : StatesA k p C L D J₀ J₁ D₀ D₁ V W X) (hB : Based p L A J₀ J₁) (ht : Tied p L J₀ J₁ C D D₀ D₁) {z : Rec × Curve}
    (hz : z ∈ V) : trim J₀ J₁ .redraw (mcd J₀ D₀ D₁ (W z.1) z.2 (X z)) = sig J₀ D₀ D₁ z := by
  refine (trim_eq (k := k) hB ht (W z.1) z.2).trans ?_
  rw [(S.back z hz).2]
  rfl

theorem family (Q : Mid3 k p J₀ J₁) (S : StatesA k p C L D J₀ J₁ D₀ D₁ V W X) (hB : Based p L A J₀ J₁) (ht : Tied p L J₀ J₁ C D D₀ D₁)
    (hv : (box₀ J₀).box.valid) : Fam V fun z => Q.C (mcd J₀ D₀ D₁ (W z.1) z.2 (X z)) := by
  have ms := meas_sig hv D₀ D₁
  have mw : Measurable fun d : ChordData => d.w := measurable_fst.comp (comap_measurable _)
  obtain ⟨v, mv, hw⟩ := S.word
  obtain ⟨f, mf, hf⟩ := S.chart
  have ok := S.ok
  have cm : ∀ z ∈ V, EqOn ((Q.C (mcd J₀ D₀ D₁ (W z.1) z.2 (X z))).before.d.f ∘ (Q.C (mcd J₀ D₀ D₁ (W z.1) z.2 (X z))).before.core)
      (fun q => Q.φ (sig J₀ D₀ D₁ z) q) (closure half) := fun z hz => by
    have := Q.common _ (ok z hz)
    rw [S.trim hB ht hz] at this
    rw [Q.d₀ _ (ok z hz)]
    exact this
  have pl : ∀ z ∈ V, ∀ i, EqOn ((Q.C (mcd J₀ D₀ D₁ (W z.1) z.2 (X z))).before.place i) (Q.pic (sig J₀ D₀ D₁ z) i) withRails :=
    fun z hz i => by
      have := Q.gPic _ (ok z hz) i
      rwa [S.trim hB ht hz] at this
  refine ⟨⟨fun t z => if t then (Q.alt (sig J₀ D₀ D₁ z)).w else v z, fun t => ?_, fun z hz t => ?_⟩,
    ⟨fun t y => if t then (Q.alt (sig J₀ D₀ D₁ y.1)).f y.2 else f y, fun t => ?_, fun z hz t => ?_⟩,
    ⟨fun y => Q.φ (sig J₀ D₀ D₁ y.1) y.2, Q.mPhi.comp ((ms.comp measurable_fst).prodMk measurable_snd), fun z hz t => ?_⟩,
    ⟨fun i y => Q.pic (sig J₀ D₀ D₁ y.1) i y.2, fun i => (Q.mPic i).comp ((ms.comp measurable_fst).prodMk measurable_snd),
      fun z hz t i => ?_⟩⟩
  · cases t
    exacts [mv, mw.comp (Q.mAlt.comp ms)]
  · have e := Q.d₀ _ (ok z hz)
    have e' := Q.d₁ _ (ok z hz)
    rw [S.trim hB ht hz] at e'
    cases t
    · exact (congrArg ChordData.w e).trans (hw z hz)
    · exact congrArg ChordData.w e'
  · cases t
    exacts [mf, Q.mF.comp ((ms.comp measurable_fst).prodMk measurable_snd)]
  · have e := Q.d₀ _ (ok z hz)
    have e' := Q.d₁ _ (ok z hz)
    rw [S.trim hB ht hz] at e'
    cases t
    · intro q hq
      exact (congrFun (congrArg ChordData.f e) q).trans (hf z hz hq)
    · intro q _
      exact congrFun (congrArg ChordData.f e') q
  · cases t
    · exact cm z hz
    · exact fun q hq => ((Q.valid _ (ok z hz)).2.2.1.1 hq).symm.trans (cm z hz hq)
  · cases t
    · exact pl z hz i
    · exact fun q hq => ((Q.valid _ (ok z hz)).2.2.2.2.1 i hq).symm.trans (pl z hz i hq)

end fam

end IGBlueprint.Lib.N11_4Rdm2
