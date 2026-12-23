import IGBlueprint.Lib.N11_4RdjName
import IGBlueprint.Lib.N11_4RdmRoot
import IGBlueprint.Lib.N11_4GekTop

/-!
# Node 11.4: `JoinPart`

The test and the label of the redrawn middle, read in the three pieces; labels which match begin with the same crossing.
`joinPart` is for every condition on the labels which contains `Root11_4R.Admissible`; `joinPart_K`, `joinPart_used` for the
labels of `N11_4Rdd2Five`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Rdj

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4Protected
open IGBlueprint.Lib.N11_4ProtectedStroke IGBlueprint.R11w IGBlueprint.R11w.Redrawn IGBlueprint.R11w.Wall
open IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdn

variable {J₀ J₁ : Junction} {D₀ D₁ : ℝ}

/-- The data of the statement. -/
def joinData {A₀ : ArcLabel} (E₀ : A₀.B.valid) (A₁ : ArcLabel) (H₀ H₁ L : ℝ) (T : Set Curve) : JoinData where
  ps := psOf A₀.B H₀
  Ch := chOf A₀ A₁ H₀ H₁ T
  Y := labels A₀.B H₀ L
  meas := meas_ps E₀ H₀
  measCh := chOf_meas _ _ _ _ _
  measY := meas_labels E₀ H₀ L

/-- The pieces of the redrawn chord as the record and the missing ends. -/
def assemble (J₀ J₁ : Junction) (D₀ D₁ : ℝ) (t : (Curve × Curve) × Curve) : Curve × Ends :=
  (glue J₀ D₀ ((box₀ J₀).box.crossing t.1.1, t.1.2), outs J₀ J₁ D₀ D₁ (t.1.1, t.2))

theorem meas_glue (ok₀ : J₀.OK) : Measurable fun t : Curve × Curve => glue J₀ D₀ ((box₀ J₀).box.crossing t.1, t.2) :=
  CurveMeas.measurable_join.comp
    (((meas_zoom _ _).comp ((meas_crossing (box_ok ok₀).1).comp measurable_fst)).prodMk measurable_snd)

theorem meas_assemble (ok₀ : J₀.OK) : Measurable (assemble J₀ J₁ D₀ D₁) := by
  have m1 : Measurable fun t : (Curve × Curve) × Curve => glue J₀ D₀ ((box₀ J₀).box.crossing t.1.1, t.1.2) :=
    (meas_glue ok₀).comp (g := fun t : Curve × Curve => glue J₀ D₀ ((box₀ J₀).box.crossing t.1, t.2)) measurable_fst
  refine m1.prodMk (measurable_pi_iff.2 fun e => ?_)
  cases e
  · show Measurable fun t : (Curve × Curve) × Curve =>
      zoomEnd J₀.e (-(h₀ J₀ D₀)) ((box₀ J₀).box.toV t.1.1)
    exact (meas_zoom _ _).comp ((meas_toV (box_ok ok₀).1).comp (measurable_fst.comp measurable_fst))
  · exact meas_rev.comp ((meas_zoom _ _).comp measurable_snd)

/-- The parts of `JoinHolds`, from the law of the pieces and the reading up. -/
theorem holds_of {k : ℝ} (ok₀ : J₀.OK) (ok₁ : J₁.OK) (hbot : J₀.e = .bottom) (htop : J₁.e = .top) (hL : J₀.L = J₁.L)
    (hh : 80 * J₀.L ≤ h₀ J₀ D₀ + h₁ J₁ D₁) {d₀ : ChordData} {c : Side → Curve} [IsFiniteMeasure (d₀.law k)]
    {K : Set (Curve × Curve)} {md : Kernel Curve Curve} {ar : Kernel (Curve × Curve) Curve}
    (P : Pieces k J₀ J₁ d₀ c D₀ D₁ K md ar) {g : PairOfCuts}
    (g0 : g .bottom = (J₀.A.mid J₀.i).gate .bottom (h₀ J₀ D₀)) (g1 : g .top = (J₁.A.mid J₁.i).gate .top (h₁ J₁ D₁))
    (hm : ∀ᵐ x ∂d₀.law k, Middle x) {T : Set Curve} (mT : MeasurableSet T)
    (hT : ∀ x, x ∈ T ↔ Middle x ∧ (J₀.A.mid J₀.i).fits .bottom (h₀ J₀ D₀) false x ∧
      (J₁.A.mid J₁.i).fits .top (h₁ J₁ D₁) false x)
    {Rc : Curve → Curve} (up : ReadUpR k J₀ J₁ d₀ c D₀ D₁ (d₀.law k) T Rc) {Ch : Set (Curve × Curve)}
    (hC : Good (J₀.A.mid J₀.i) (J₁.A.mid J₁.i) (h₀ J₀ D₀) (h₁ J₁ D₁) T Ch) :
    AEMeasurable (fun x : Curve => (x.betweenCuts g, x.ends g)) ((d₀.law k).restrict T) ∧
      ((d₀.law k).restrict T).map (fun x : Curve => (x.betweenCuts g, x.ends g)) =
        (((fr k J₀ d₀ D₀ ⊗ₘ md).restrict {t | ((box₀ J₀).box.crossing t.1, t.2) ∈ Ch}) ⊗ₘ ar).map
          (assemble J₀ J₁ D₀ D₁) := by
  have := P.finM
  have := P.finA
  set G : Curve → (Curve × Curve) × Curve :=
    fun x => ((piA J₀ D₀ x, arm J₁ D₁ (piB J₀ D₀ x)), tail₁ J₁ D₁ (piB J₀ D₀ x)) with hG
  have mb := meas_piB (D₀ := D₀) ok₀
  have mG : Measurable G := ((meas_piA ok₀).prodMk ((meas_arm ok₁).comp mb)).prodMk ((meas_tail₁ ok₁).comp mb)
  have mH := meas_assemble (J₁ := J₁) (D₀ := D₀) (D₁ := D₁) ok₀
  have e0 : ∀ x ∈ T, (x.betweenCuts g, x.ends g) = assemble J₀ J₁ D₀ D₁ (G x) ∧
      (box₁ J₁).outer.follows (tail₁ J₁ D₁ (piB J₀ D₀ x)) := fun x hx =>
    mids ok₀ ok₁ hbot htop hL hh g0 g1 ((hT x).1 hx).1 ((hT x).1 hx).2.1 ((hT x).1 hx).2.2
  have e1 : (fun x : Curve => (x.betweenCuts g, x.ends g)) =ᵐ[(d₀.law k).restrict T] fun x => assemble J₀ J₁ D₀ D₁ (G x) :=
    (ae_restrict_iff' mT).2 (Eventually.of_forall fun x hx => (e0 x hx).1)
  refine ⟨(mH.comp mG).aemeasurable.congr e1.symm, ?_⟩
  have mS : MeasurableSet {t : Curve × Curve | ((box₀ J₀).box.crossing t.1, t.2) ∈ Ch} :=
    hC.meas.preimage (((meas_crossing (box_ok ok₀).1).comp measurable_fst).prodMk measurable_snd)
  have mst : MeasurableSet {x | zoomEnd J₀.e (h₀ J₀ D₀) x ∈ (box₀ J₀).startEvent} :=
    ((front_arcsR (box_ok ok₀)).meas.preimage (meas_toW (box_ok ok₀).1)).preimage (meas_zoom _ _)
  have mQ : MeasurableSet {x | (piA J₀ D₀ x, piB J₀ D₀ x) ∈ K ∧ (box₁ J₁).outer.follows (tail₁ J₁ D₁ (piB J₀ D₀ x))} :=
    (P.measK.preimage ((meas_piA ok₀).prodMk mb)).inter
      ((meas_follows (box_ok ok₁).2.2.1).preimage ((meas_tail₁ ok₁).comp mb))
  have mSG : MeasurableSet (G ⁻¹' ({t : Curve × Curve | ((box₀ J₀).box.crossing t.1, t.2) ∈ Ch} ×ˢ univ)) :=
    mG (mS.prod .univ)
  rw [Measure.map_congr e1, compProd_restrict_fst _ _ mS, P.law, Measure.restrict_map mG (mS.prod .univ),
    Measure.map_map mH mG, Measure.restrict_restrict mSG, Measure.restrict_restrict (mSG.inter mQ)]
  refine congrArg (fun μ : Measure Curve => μ.map (assemble J₀ J₁ D₀ D₁ ∘ G)) (Measure.restrict_congr_set ?_)
  filter_upwards [up, P.stop, P.hit, hm] with x h1 h2 h3 h4
  have nm : ((box₀ J₀).box.crossing (piA J₀ D₀ x), arm J₁ D₁ (piB J₀ D₀ x)) =
      (fst₀ (J₀.A.mid J₀.i).B (h₀ J₀ D₀) x, armT (J₁.A.mid J₁.i).B (h₁ J₁ D₁) (rst₀ (J₀.A.mid J₀.i).B (h₀ J₀ D₀) x)) := by
    rw [name_fst ok₀ hbot, name_arm ok₁ htop, name_rst ok₀ hbot]
  refine propext ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨hs, m, ha, hp, -⟩ := h1 hx
    refine ⟨⟨⟨?_, mem_univ _⟩, h2 hs m ha hp, (e0 x hx).2⟩, hs⟩
    show ((box₀ J₀).box.crossing (piA J₀ D₀ x), arm J₁ D₁ (piB J₀ D₀ x)) ∈ Ch
    rw [nm]
    exact hC.mem x hx
  · obtain ⟨⟨⟨hCh, -⟩, hK, htl⟩, hs⟩ := hx
    have hCh' : ((box₀ J₀).box.crossing (piA J₀ D₀ x), arm J₁ D₁ (piB J₀ D₀ x)) ∈ Ch := hCh
    rw [nm] at hCh'
    have hit := h3 hs hK
    have hf : (box₀ J₀).front (piA J₀ D₀ x) := hs
    obtain ⟨-, -, -, f4, f5⟩ := hf
    refine hC.back x h4 ⟨?_, ?_, ?_, ?_⟩ hCh'
    · rw [← name_piA ok₀ hbot, ← box_eq ok₀, ← outer_eq ok₀]; exact f4
    · rw [← name_piA ok₀ hbot, ← box_eq ok₀]; exact f5.1
    · rw [← name_rst ok₀ hbot, ← box_eq ok₁, ← htop]; exact hit
    · rw [← name_rst ok₀ hbot, ← name_tail ok₁ htop, ← outer_eq ok₁]; exact htl

/-- The label is read back. -/
theorem read_of {k : ℝ} (ok₀ : J₀.OK) (ok₁ : J₁.OK) (hbot : J₀.e = .bottom) (htop : J₁.e = .top)
    {d₀ : ChordData} {c : Side → Curve}
    {K : Set (Curve × Curve)} {md : Kernel Curve Curve} {ar : Kernel (Curve × Curve) Curve}
    (P : Pieces k J₀ J₁ d₀ c D₀ D₁ K md ar) :
    ∀ᵐ u ∂fr k J₀ d₀ D₀, ∀ᵐ m ∂midL k J₀ J₁ d₀ c D₀ D₁ u,
      psOf (J₀.A.mid J₀.i).B (h₀ J₀ D₀) (glue J₀ D₀ ((box₀ J₀).box.crossing u, m)) = ((box₀ J₀).box.crossing u, m) ∧
        glue J₀ D₀ ((box₀ J₀).box.crossing u, m) ∈ labels (J₀.A.mid J₀.i).B (h₀ J₀ D₀) J₀.L := by
  have O₀ := tubeOK_of ok₀
  have O₁ := tubeOK_of ok₁
  have mg := meas_glue (D₀ := D₀) ok₀
  have mc : Measurable fun t : Curve × Curve => ((box₀ J₀).box.crossing t.1, t.2) :=
    ((meas_crossing (box_ok ok₀).1).comp measurable_fst).prodMk measurable_snd
  refine P.two {t | psOf (J₀.A.mid J₀.i).B (h₀ J₀ D₀) (glue J₀ D₀ ((box₀ J₀).box.crossing t.1, t.2)) =
      ((box₀ J₀).box.crossing t.1, t.2) ∧
      glue J₀ D₀ ((box₀ J₀).box.crossing t.1, t.2) ∈ labels (J₀.A.mid J₀.i).B (h₀ J₀ D₀) J₀.L}
    ((measurableSet_eq_fun ((meas_ps O₀.box _).comp mg) mc).inter ((meas_labels O₀.box _ _).preimage mg))
    (Eventually.of_forall fun x hs _ => ?_)
  have hf : (box₀ J₀).front (piA J₀ D₀ x) := hs
  obtain ⟨-, f2, f3, -, -⟩ := hf
  have cr := (box_ok ok₀).2.2.2.2.2.2.2.1 _ f3
  show psOf _ _ (glue J₀ D₀ ((box₀ J₀).box.crossing (piA J₀ D₀ x), arm J₁ D₁ (piB J₀ D₀ x))) =
    ((box₀ J₀).box.crossing (piA J₀ D₀ x), arm J₁ D₁ (piB J₀ D₀ x)) ∧
    glue J₀ D₀ ((box₀ J₀).box.crossing (piA J₀ D₀ x), arm J₁ D₁ (piB J₀ D₀ x)) ∈ _
  rw [name_glue hbot, name_fst ok₀ hbot, name_arm ok₁ htop, name_rst ok₀ hbot]
  refine psOf_lab O₀.box O₁.box _ _ _ x ?_ fun q hq => ?_
  · rw [← name_piA ok₀ hbot, ← box_eq ok₀]; exact f2
  · rw [← name_fst ok₀ hbot] at hq
    obtain ⟨z, hz, e⟩ := cr.2.2.2 hq
    refine band_near O₀.pos (O₀.area ?_)
    rw [← box_eq ok₀]
    exact ⟨z, hz.1.1, e⟩

/-- **`JoinPart`**, for every condition on the labels which contains `Root11_4R.Admissible`. -/
theorem joinPart {Adm : Profile → ℝ → Scheme → Prop} (hAdm : ∀ {p L A}, Adm p L A → Root11_4R.Admissible p L A)
    {k : ℝ} (hk : ordinary k) {p : Profile} (hp : p.valid) (h1 : p.one = none) : JoinPart Adm k p := by
  filter_upwards [Rdm.redrawPiecesC hk hp h1] with L hP A hA J₀ J₁ b
  have hA' : Redrawn.Admissible0 p L A := hAdm hA
  obtain ⟨Dm, hP⟩ := hP A hA' J₀ J₁ b.ends b.bot b.top b.prof b.len b.lab₀ b.lab₁
  have ok₀ := b.ends.ok₀
  have ok₁ := b.ends.ok₁
  have E₀ : (J₀.A.mid J₀.i).B.valid := (tubeOK_of ok₀).box
  have len := b.len
  refine ⟨max Dm (40 * L), 40 * L, fun C D => joinData E₀ (J₁.A.mid J₁.i) (C.height L D true .bottom)
    (C.height L D true .top) L (C.mTest L D true false), fun C D D₀ D₁ hD t => ⟨fun w hw => ?_, fun R hR y hy y' hy' h => ?_⟩⟩
  swap
  · exact near_fst E₀ hR hy hy' (h .bottom)
  have hD1 := (le_max_left _ _).trans hD
  have hD2 := (le_max_right _ _).trans hD
  obtain ⟨hwT, hch⟩ := hw
  have hS : usable (shields w) := hwT.1.1
  obtain ⟨r₀, r₁, ρ, N₀, B₀, -, -, -, S, up⟩ := hP C t.compat D t.clear true D₀ D₁ (hD1.trans t.low₀) (hD1.trans t.low₁)
    t.lab₀ t.lab₁ t.hgt₀ t.hgt₁ t.ne t.mid₀ t.mid₁ t.edge₀ t.edge₁ t.deep₀ t.deep₁ w hwT hch
  have o0 : 0 ≤ (J₀.box .free).off := mul_nonneg (Nat.cast_nonneg _) ok₀.pos.le
  have o1 : 0 ≤ (J₁.box .free).off := mul_nonneg (Nat.cast_nonneg _) ok₁.pos.le
  have hh : 80 * J₀.L ≤ h₀ J₀ D₀ + h₁ J₁ D₁ := by
    have := t.low₀; have := t.low₁
    unfold h₀ h₁; rw [len]; linarith
  obtain ⟨hg, hl, hla, hgo⟩ := redraw_good hk hp hS
  obtain ⟨K, md, ar, P⟩ := law_pieces hk b.ends b.bot b.top hh hg hl hla hgo S
  have mT := meas_mTest hA' C D true
  have hT : ∀ x, x ∈ C.mTest L D true false ↔ Middle x ∧ (J₀.A.mid J₀.i).fits .bottom (h₀ J₀ D₀) false x ∧
      (J₁.A.mid J₁.i).fits .top (h₁ J₁ D₁) false x := by
    intro x
    rw [← t.lab₀, ← t.lab₁, ← t.hgt₀, ← t.hgt₁]
    exact ⟨fun h => ⟨h.1, h.2 .bottom, h.2 .top⟩, fun h => ⟨h.1, fun e => by cases e; exacts [h.2.1, h.2.2]⟩⟩
  have O₀ := tubeOK_wide ok₀
  have O₁ := tubeOK_wide ok₁
  rw [b.bot] at O₀
  rw [b.top, ← b.ends.scale] at O₁
  have hC := chOf_good (exists_good O₀ O₁ (ok₀.valid.1 J₀.i).2.2.2.1 (ok₁.valid.1 J₁.i).2.2.2.1
    (by have := ok₀.pos; linarith) mT hT)
  have : IsProbabilityMeasure ((redrawData k p (shields w)).law k) := law_prob hk hg
  have g0 : C.mCut L D true .bottom = (J₀.A.mid J₀.i).gate .bottom (h₀ J₀ D₀) := by
    show (C.label true .bottom).gate .bottom (C.height L D true .bottom) = _
    rw [t.lab₀, t.hgt₀]
  have g1 : C.mCut L D true .top = (J₁.A.mid J₁.i).gate .top (h₁ J₁ D₁) := by
    show (C.label true .top).gate .top (C.height L D true .top) = _
    rw [t.lab₁, t.hgt₁]
  obtain ⟨a1, a2⟩ := holds_of ok₀ ok₁ b.bot b.top b.ends.scale hh P g0 g1 (ae_middle hk h1 hp hS) mT hT up hC
  have rd := read_of ok₀ ok₁ b.bot b.top P
  rw [← t.hgt₀, ← t.hgt₁] at a2
  rw [← t.hgt₀, len] at rd
  exact ⟨rd, a1, md, ar, P.finM, P.finA, P.mid, P.arr, a2⟩

/-- `JoinPart` for the labels of `redrawForK_of_five`. -/
theorem joinPart_K (k : ℝ) (p : Profile) (hk : ordinary k) (hp : p.valid) (h1 : p.one = none) :
    JoinPart N11_4Gek.AdmUsedK k p := joinPart (fun h => h.used.1.redraw) hk hp h1

/-- `JoinPart` for the labels of `redrawFor_of_five`. -/
theorem joinPart_used (k : ℝ) (p : Profile) (hk : ordinary k) (hp : p.valid) (h1 : p.one = none) :
    JoinPart N11_4Geo.AdmUsed k p := joinPart (fun h => h.1.redraw) hk hp h1

end IGBlueprint.Lib.N11_4Rdj

end
