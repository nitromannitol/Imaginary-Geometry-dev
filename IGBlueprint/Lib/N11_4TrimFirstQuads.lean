import IGBlueprint.Lib.N11_4TrimRoot
import IGBlueprint.Lib.N11_4ClearBorel

/-!
# Node 11.4: the first gates of the trimmed middle comparison from their physical pictures

`TrimFirstQuads` is `TrimFirstGates` with no gate in chart coordinates: one asks only for the
alternative chord and for physical pictures `W z i` of the two gates, measurable in the trimmed
record and clear for the chord.  `trimFirstGates_of_quads` reads the gates in the coordinates of
both chords.

`TrimAltPictures` asks still less: the pictures are clear for the alternative chord at the records
of the chords only, and `ClearPicBorel` gives the Borel set of records.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_4

open MeasureTheory Set Filter Topology Metric
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4Rdm2

/-- What is asked at one chord of the path. -/
structure TrimQuadAt (J₀ J₁ : Junction) (κ : Shape) (alt : (ℝ × ℝ) × Key → ChordData)
    (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph)
    (x : MidChord) (N : ℕ) (B : ℝ) : Prop where
  bounded₀ : x.d.bounded N B
  bounded₁ : (alt (trim J₀ J₁ κ x)).bounded N B
  same : ∀ i, EqOn (W (trim J₀ J₁ κ x) i) (phys (x.key J₀ J₁ κ) i) withRails
  clear : ∀ i, ClearPic x.d (phys (x.key J₀ J₁ κ) i)
  disj : Disjoint (phys (x.key J₀ J₁ κ) 0 '' withRails) (phys (x.key J₀ J₁ κ) 1 '' withRails)
  -- the two preimages reached from inside a gate carry the same reading
  rails : ∀ i, ∀ z ∈ withRails \ rect, ∀ u v : Sph,
    Tendsto (fun n => InverseOn x.d.f half (phys (x.key J₀ J₁ κ) i (inner n z))) atTop (𝓝 u) →
    Tendsto (fun n => InverseOn (alt (trim J₀ J₁ κ x)).f half (phys (x.key J₀ J₁ κ) i (inner n z)))
      atTop (𝓝 v) →
    x.d.sameReading (alt (trim J₀ J₁ κ x)) u v
  -- each domain has its own part: at the other end the alternative chord does not see the flanks
  -- beyond their cuts, so the two parts differ there until a third gate
  part : ∃ U V : Set Sph,
    U = connectedComponentIn (x.d.region \ ⋃ i, phys (x.key J₀ J₁ κ) i '' transverse)
      (phys (x.key J₀ J₁ κ) 0 ⟨-2, 1/2⟩) ∧
    V = connectedComponentIn
      ((alt (trim J₀ J₁ κ x)).region \ ⋃ i, phys (x.key J₀ J₁ κ) i '' transverse)
      (phys (x.key J₀ J₁ κ) 0 ⟨-2, 1/2⟩) ∧
    (∀ i, ∀ w ∈ rect, (phys (x.key J₀ J₁ κ) i w ∈ U ↔ w.re < 0) ∧
      (phys (x.key J₀ J₁ κ) i w ∈ V ↔ w.re < 0)) ∧
    ∀ m, x.Arc J₀ J₁ κ m → m.openTrace ⊆ U ∧
      Disjoint m.trace (⋃ i, phys (x.key J₀ J₁ κ) i '' withRails)
  -- the part cut off meets a flank beyond its trimmed part only at the other end
  short₀ : ∀ t, closure (connectedComponentIn
      (x.d.region \ ⋃ i, phys (x.key J₀ J₁ κ) i '' transverse)
      (phys (x.key J₀ J₁ κ) 0 ⟨-2, 1/2⟩)) ∩ (x.c t).trace ⊆
    ((trim J₀ J₁ κ x).2.1 t).trace ∪ ((x.c t).cutTo J₁.e (cutOf J₁ κ t x.D₁)).trace

/-- The alternative chord and the physical pictures of the two gates at the first end. -/
def TrimFirstQuads (κ : Shape) : Prop := MidSetupAt κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ =>
  ∃ (N : ℕ) (B : ℝ), 0 < B ∧ ∃ (alt : (ℝ × ℝ) × Key → ChordData)
    (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph),
    Measurable alt ∧ Measurable (fun p : ((ℝ × ℝ) × Key) × Sph => (alt p.1).f p.2) ∧
    (∀ i, Measurable fun p : ((ℝ × ℝ) × Key) × ℂ => W p.1 i p.2) ∧
    (∃ R : Set ((ℝ × ℝ) × Key), MeasurableSet R ∧
      (∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → trim J₀ J₁ κ x ∈ R) ∧
      ∀ z ∈ R, (alt z).good ∧ ∀ i, ClearPic (alt z) (W z i)) ∧
    (∀ x y : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → y.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ →
      HalfFlanks x → HalfFlanks y →
      x.key J₀ J₁ κ = y.key J₀ J₁ κ → ∀ Z : Region, IsOpen Z → x.d.agrees y.d Z →
        (alt (trim J₀ J₁ κ x)).agrees (alt (trim J₀ J₁ κ y)) Z) ∧
    (∀ x y : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → y.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ →
      HalfFlanks x → HalfFlanks y →
      x.key J₀ J₁ κ = y.key J₀ J₁ κ → ∀ J ∈ ({J₀, J₁} : Set Junction), ∀ a : ℝ,
        (∀ s, OrderedMatch (J.e.near a) (x.c s) (y.c s)) →
        InOrder (alt (trim J₀ J₁ κ x)) (alt (trim J₀ J₁ κ y)) (J.e.near a)) ∧
    GateBounds phys (trimKeys J₀ J₁ κ r₀ r₁ ρ N₀ B₀) ∧
    GateLevels J₀ J₁ phys (trimKeys J₀ J₁ κ r₀ r₁ ρ N₀ B₀) ∧
    ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → TrimQuadAt J₀ J₁ κ alt phys W x N B

/-- The gates of both chords read from the physical pictures, at one setting. -/
theorem gates_of_pictures {J₀ J₁ : Junction} {κ : Shape} {r₀ r₁ : Side → ℝ}
    {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ} {N : ℕ} {B : ℝ} {alt : (ℝ × ℝ) × Key → ChordData}
    {phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph} {W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph}
    (haltf : Measurable fun p : ((ℝ × ℝ) × Key) × Sph => (alt p.1).f p.2)
    (hW : ∀ i, Measurable fun p : ((ℝ × ℝ) × Key) × ℂ => W p.1 i p.2)
    {R : Set ((ℝ × ℝ) × Key)} (hR : MeasurableSet R)
    (hOKR : ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → trim J₀ J₁ κ x ∈ R)
    (hRa : ∀ z ∈ R, (alt z).good ∧ ∀ i, ClearPic (alt z) (W z i))
    (hat : ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
      TrimQuadAt J₀ J₁ κ alt phys W x N B) :
    ∃ (g₀ : MidChord → Fin 2 → Gate) (g₁ : (ℝ × ℝ) × Key → Fin 2 → Gate),
      (∀ i, Measurable fun p : ((ℝ × ℝ) × Key) × ℂ => g₁ p.1 i p.2) ∧
      (∀ z ∈ R, ContinuousOn (alt z).f (closure half) ∧ InjOn (alt z).f half ∧
        ∀ i, ContinuousOn (g₁ z i) withRails) ∧
      ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
        TrimFirstAt J₀ J₁ κ alt phys g₀ g₁ x N B := by
  classical
  have hex : ∀ z ∈ R, ∀ i, ∃ g : Gate, Rails g (alt z) ∧ EqOn ((alt z).f ∘ g) (W z i) withRails :=
    fun z hz i => exists_rails (hRa z hz).1 ((hRa z hz).2 i).cont ((hRa z hz).2 i).inj
      ((hRa z hz).2 i).maps ((hRa z hz).2 i).off
  have hex0 : ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → ∀ i, ∃ g : Gate, Rails g x.d ∧
      EqOn (x.d.f ∘ g) (phys (x.key J₀ J₁ κ) i) withRails := fun x ok hsim i =>
    have c := (hat x ok hsim).clear i
    exists_rails ok.good c.cont c.inj c.maps c.off
  choose g₁' hg₁r hg₁e using hex
  choose g₀' hg₀r hg₀e using hex0
  set g₁ : (ℝ × ℝ) × Key → Fin 2 → Gate := fun z i w =>
    if h : z ∈ R ∧ w ∈ withRails then g₁' z h.1 i w else pt 0 with hg₁
  set g₀ : MidChord → Fin 2 → Gate := fun x i =>
    if ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ ∧ HalfFlanks x then g₀' x ok.1 ok.2 i else fun _ => pt 0 with hg₀
  have e₁ : ∀ z (hz : z ∈ R) i, EqOn (g₁ z i) (g₁' z hz i) withRails := by
    intro z hz i w hw
    rw [hg₁]
    exact dif_pos ⟨hz, hw⟩
  have e₀ : ∀ x (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hsim : HalfFlanks x) i, g₀ x i = g₀' x ok hsim i := by
    intro x ok hsim i
    rw [hg₀]
    dsimp only
    rw [dif_pos ⟨ok, hsim⟩]
  have hr₁' : ∀ z (hz : z ∈ R) i, Rails (g₁ z i) (alt z) := by
    intro z hz i
    have hr := hg₁r z hz i
    have he := e₁ z hz i
    have hsub : rect ⊆ withRails := fun z hz => ⟨hz.1, Ioo_subset_Icc_self hz.2⟩
    refine ⟨hr.cont.congr he, hr.inj.congr he.symm, hr.maps.congr ((he.symm).mono hsub),
      fun w hw => ?_⟩
    rw [he hw.1]
    exact hr.rails w hw
  have heq₁ : ∀ z (hz : z ∈ R) i, EqOn ((alt z).f ∘ g₁ z i) (W z i) withRails := by
    intro z hz i w hw
    show (alt z).f (g₁ z i w) = W z i w
    rw [e₁ z hz i hw]
    exact hg₁e z hz i hw
  have hm₁ : ∀ i, Measurable fun p : ((ℝ × ℝ) × Key) × ℂ => g₁ p.1 i p.2 := by
    intro i
    letI : MetricSpace Sph := CurveBorel.sphMetric
    set S : Set (((ℝ × ℝ) × Key) × ℂ) := {p | p.1 ∈ R ∧ p.2 ∈ withRails} with hS
    have hSm : MeasurableSet S := (measurable_fst hR).inter
      (measurable_snd measurableSet_withRails)
    have hinv := measurable_chart_inverse (X := (ℝ × ℝ) × Key) (f := fun z => (alt z).f) hR
      (fun u => haltf.comp (measurable_id.prodMk measurable_const))
      (fun z hz => (hRa z hz).1.2.1.2.mono subset_closure)
      (fun z hz => (hRa z hz).1.2.1.1.2.2.1.injOn)
    set F : ℕ → ((ℝ × ℝ) × Key) × ℂ → Sph := fun n p =>
      if p ∈ S then (if p.1 ∈ R then InverseOn (alt p.1).f half (W p.1 i (inner n p.2)) else pt 0)
      else pt 0 with hF
    have hFm : ∀ n, Measurable (F n) := by
      intro n
      refine Measurable.ite hSm ?_ measurable_const
      exact hinv.comp (measurable_fst.prodMk ((hW i).comp
        (measurable_fst.prodMk ((continuous_inner n).measurable.comp measurable_snd))))
    refine measurable_of_tendsto_metrizable hFm (tendsto_pi_nhds.2 fun p => ?_)
    by_cases hp : p ∈ S
    · have hlim := tendsto_gate_inverse (hRa _ hp.1).1 (hr₁' _ hp.1 i) (heq₁ _ hp.1 i) hp.2
      refine hlim.congr fun n => ?_
      rw [hF]
      dsimp only
      rw [if_pos hp, if_pos hp.1]
    · have h0 : g₁ p.1 i p.2 = pt 0 := by
        rw [hg₁]
        exact dif_neg hp
      rw [h0]
      refine tendsto_const_nhds.congr fun n => ?_
      rw [hF]
      dsimp only
      rw [if_neg hp]
  refine ⟨g₀, g₁, hm₁, fun z hz => ?_, fun x ok hsim => ?_⟩
  · exact ⟨(hRa z hz).1.2.1.2, (hRa z hz).1.2.1.1.2.2.1.injOn, fun i => (hr₁' z hz i).cont⟩
  have hx := hat x ok hsim
  have hz := hOKR x ok hsim
  have hr₀ : ∀ i, Rails (g₀ x i) x.d := fun i => e₀ x ok hsim i ▸ hg₀r x ok hsim i
  have heq₀ : ∀ i, EqOn (x.d.f ∘ g₀ x i) (phys (x.key J₀ J₁ κ) i) withRails := fun i =>
    e₀ x ok hsim i ▸ hg₀e x ok hsim i
  have heq : ∀ i, EqOn ((alt (trim J₀ J₁ κ x)).f ∘ g₁ (trim J₀ J₁ κ x) i)
      (phys (x.key J₀ J₁ κ) i) withRails := fun i => (heq₁ _ hz i).trans (hx.same i)
  have hdisj : ∀ (g : Fin 2 → Gate) (f : SphereMap),
      (∀ i, EqOn (f ∘ g i) (phys (x.key J₀ J₁ κ) i) withRails) →
      Disjoint (g 0 '' withRails) (g 1 '' withRails) := by
    intro g f hg
    refine disjoint_left.2 ?_
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, e⟩
    refine disjoint_left.1 hx.disj ⟨a, ha, (hg 0 ha).symm⟩ ⟨b, hb, ?_⟩
    exact (hg 1 hb).symm.trans (congrArg f e)
  refine
    { bounded₀ := hx.bounded₀, good₁ := (hRa _ hz).1, bounded₁ := hx.bounded₁, gates₀ := hr₀,
      gates₁ := hr₁' _ hz, disj₀ := hdisj (g₀ x) x.d.f heq₀,
      disj₁ := hdisj (g₁ (trim J₀ J₁ κ x)) _ heq, place₀ := heq₀, place₁ := heq,
      rails := fun i w hw => ?_, part := hx.part, short₀ := hx.short₀ }
  refine hx.rails i w hw _ _ ?_ ?_
  · exact tendsto_gate_inverse ok.good (hr₀ i) (heq₀ i) hw.1
  · exact tendsto_gate_inverse (hRa _ hz).1 (hr₁' _ hz i) (heq i) hw.1

theorem trimFirstGates_of_quads {κ : Shape} (h : TrimFirstQuads κ) : TrimFirstGates κ := by
  intro J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀
  obtain ⟨N, B, hB, alt, phys, W, halt, haltf, hW, ⟨R, hR, hOKR, hRa⟩, hloc,
    hord, hgb, hgl, hat⟩ := h J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀
  obtain ⟨g₀, g₁, hm₁, hc, hfirst⟩ := gates_of_pictures haltf hW hR hOKR hRa hat
  exact ⟨N, B, hB, alt, phys, g₀, g₁, halt, haltf, hm₁, ⟨R, hR, hOKR, hc⟩, hloc, hord, hgb, hgl,
    hfirst⟩

/-- As `TrimFirstQuads`, with clearness for the alternative chord only at the records of the chords. -/
def TrimAltPictures (κ : Shape) : Prop := MidSetupAt κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ =>
  ∃ (N : ℕ) (B : ℝ), 0 < B ∧ ∃ (alt : (ℝ × ℝ) × Key → ChordData)
    (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph),
    Measurable alt ∧ Measurable (fun p : ((ℝ × ℝ) × Key) × Sph => (alt p.1).f p.2) ∧
    (∀ i, Measurable fun p : ((ℝ × ℝ) × Key) × ℂ => W p.1 i p.2) ∧
    (∃ R : Set ((ℝ × ℝ) × Key), MeasurableSet R ∧
      (∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → trim J₀ J₁ κ x ∈ R) ∧
      ∀ z ∈ R, (alt z).good ∧ ∀ i, ContinuousOn (W z i) withRails) ∧
    (∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
      ∀ i, ClearPic (alt (trim J₀ J₁ κ x)) (W (trim J₀ J₁ κ x) i)) ∧
    (∀ x y : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → y.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ →
      HalfFlanks x → HalfFlanks y →
      x.key J₀ J₁ κ = y.key J₀ J₁ κ → ∀ Z : Region, IsOpen Z → x.d.agrees y.d Z →
        (alt (trim J₀ J₁ κ x)).agrees (alt (trim J₀ J₁ κ y)) Z) ∧
    (∀ x y : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → y.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ →
      HalfFlanks x → HalfFlanks y →
      x.key J₀ J₁ κ = y.key J₀ J₁ κ → ∀ J ∈ ({J₀, J₁} : Set Junction), ∀ a : ℝ,
        (∀ s, OrderedMatch (J.e.near a) (x.c s) (y.c s)) →
        InOrder (alt (trim J₀ J₁ κ x)) (alt (trim J₀ J₁ κ y)) (J.e.near a)) ∧
    GateBounds phys (trimKeys J₀ J₁ κ r₀ r₁ ρ N₀ B₀) ∧
    GateLevels J₀ J₁ phys (trimKeys J₀ J₁ κ r₀ r₁ ρ N₀ B₀) ∧
    ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → TrimQuadAt J₀ J₁ κ alt phys W x N B

theorem trimFirstQuads_of_pictures {κ : Shape} (h : TrimAltPictures κ) (hM : ClearPicBorel) :
    TrimFirstQuads κ := by
  intro J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀
  obtain ⟨N, B, hB, alt, phys, W, halt, haltf, hW, ⟨R, hR, hOKR, hRa⟩, hcl, hloc, hord, hgb, hgl,
    hat⟩ := h J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀
  have hclear : ∀ i, MeasurableSet {z | z ∈ R ∧ ClearPic (alt z) (W z i)} := fun i =>
    hM ((ℝ × ℝ) × Key) alt (fun z => W z i) R hR halt haltf (hW i) (fun z hz => (hRa z hz).1)
      (fun z hz => (hRa z hz).2 i)
  refine ⟨N, B, hB, alt, phys, W, halt, haltf, hW,
    ⟨R ∩ ⋂ i, {z | z ∈ R ∧ ClearPic (alt z) (W z i)}, hR.inter (MeasurableSet.iInter hclear),
      fun x ok hsim => ⟨hOKR x ok hsim, mem_iInter.2 fun i => ⟨hOKR x ok hsim, hcl x ok hsim i⟩⟩,
      fun z hz => ⟨(hRa z hz.1).1, fun i => (mem_iInter.1 hz.2 i).2⟩⟩,
    hloc, hord, hgb, hgl, hat⟩

theorem trimFirstGates_of_pictures {κ : Shape} (h : TrimAltPictures κ) (hM : ClearPicBorel) :
    TrimFirstGates κ :=
  trimFirstGates_of_quads (trimFirstQuads_of_pictures h hM)

end IGBlueprint.Lib.N11_4
