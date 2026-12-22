import IGBlueprint.S29Cones
import IGBlueprint.S29Banks
import IGBlueprint.S28Graph
import IGBlueprint.S32Contour
import IGBlueprint.Lib.N34_3_LensShift
import IGBlueprint.Lib.N34_3_RoomTools
import IGBlueprint.Lib.N34_3_NoiseDefs
import IGBlueprint.Lib.N34_4MarkDefs
import IGBlueprint.Lib.N34_4PocketNoise
import IGBlueprint.Lib.N34_4RayWalls
import IGBlueprint.Lib.N34_4ChartSide
import IGBlueprint.Lib.N34_4ShiftTouch
import IGBlueprint.Lib.N34_4MarkMeasurable
import IGBlueprint.Lib.N34_4MarkInverse
import IGBlueprint.Lib.N34_4PocketRoom
import IGBlueprint.Lib.N34_4PocketAt
import IGBlueprint.Lib.N34_4PocketBank
import IGBlueprint.Lib.N34_4PocketChart
import IGBlueprint.Lib.N34_4PocketTurn
import IGBlueprint.Lib.N34_4TransitFree
import IGBlueprint.Lib.N34_4RightEvent
import IGBlueprint.Lib.N27_1TurnShift
import IGBlueprint.Lib.N34_4_MarkLaw
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N29_8LensTurn

/-! Node 34.4: the geometry at the mark. The lens at the mark of the complement of the first ray, composed
with the chart of the left pocket of the second ray that holds the mark, is the right disk lens one sheet
up, and the turns add up. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint.Lib.N34_3

variable {Ω : Type} [MeasurableSpace Ω]

/-- `mark_sample` with the right event as a premise. -/
theorem mark_sample_premise (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (H : Ω → PlaneField) (γ : Ω → Fin 2 → Ray) (S : Marked k P z h L R H γ)
    (h29_7 : type_of% @IGBlueprint.n29_7) (h29_8 : type_of% @IGBlueprint.n29_8)
    (w : ℂ) (hw : w ≠ z)
    (hm : ∀ᵐ a ∂P.map (rayA γ), ∃ f : Lens, f.based (fp k) (π/2) a ∧ f.scaled ∧ w-z ∈ f.physical) :
    ∀ᵐ x ∂P, w ∈ points ((ordinaryContour k (h x)).openSide z .right) →
      ∀ (y : ℕ → ℂ) (p : Pocket),
      let f := markLens k (w-z) (rayA γ x)
      let l := rightLens k z w L R x
      (∀ n, Inv f (pts (w-z) n) (y n)) →
      PocketAt .left p y (f.transit (fp k) (3*π/2) (rayB γ x)) →
        InjOn f.project QuantumZipper.H ∧
          EqOn l.project (f.project ∘ localCoord p.chart) QuantumZipper.H ∧
          EqOn (fun u => (l.liftMap u).im + l.argument u)
            (fun u => (f.liftMap (localCoord p.chart u)).im +
              f.argument (localCoord p.chart u) + p.arg u - fullTurn) QuantumZipper.H := by
  have htri : AEMeasurable (triple k γ H) P := triple_aemeasurable k P H γ S.hk S.hc
    fun k α β P θ γ hk ha hl ho hr h hc => ((h29_8 k α β P θ γ hk ha hl ho hr).1 h hc).2
  have hray : AEMeasurable (rayA γ) P := measurable_fst.comp_aemeasurable htri
  obtain ⟨hgood, hq, hd⟩ := seed_facts k S.hk
  filter_upwards [ray_walls k P z h L R H γ S, ae_strip_companion hgood hq S.hc hd,
    transit_free k P z h L R H γ S h29_7 h29_8 w hw hm, S.hae, S.hg, ae_of_ae_map hray hm]
    with x hwalls hstrip hfree hae hg hf hright
  intro y p f l hy hat
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hstrip
  obtain ⟨-, -, -, hup, hupB, hdown, hexp, hdom⟩ := hwalls
  set α := rayA γ x with hα
  set β := rayB γ x with hβ
  have hfs : f.based (fp k) (π/2) α ∧ f.scaled ∧ w-z ∈ f.physical := Classical.epsilon_spec hf
  have hfv : f.valid := hfs.1.1.1
  have hex : ∃ l : Lens, l.atWalls k (wallData L R x) .right ∧ l.scaled ∧ w-z ∈ l.physical := by
    obtain ⟨-, hU, -⟩ := hg .right
    obtain ⟨l', h1, h2, h3⟩ := hU _ ⟨w, hright, rfl⟩
    have hwl : w ∈ points (l'.window z) := by
      rw [h3]
      exact mem_connectedComponentIn hright
    obtain ⟨b, hb, hbw⟩ := (interior_subset hwl : w ∈ (fun u => u+z) '' l'.physical)
    exact ⟨l', h1, h2, by rw [← hbw]; simpa using hb⟩
  have hls : l.atWalls k (wallData L R x) .right ∧ l.scaled ∧ w-z ∈ l.physical :=
    Classical.epsilon_spec hex
  -- the walls of `l`, one sheet down
  set B0 := sheets (fp k) (-π/2) (wallData L R x).2 0 with hB0
  set A0 := sheets (fp k) (π/2) (wallData L R x).1 0 with hA0
  have hlw : l.incident B0 A0 ∧ l.calibrated B0 A0 := hls.1
  have hA0' : A0 = sheets (fp k) (π/2) α 0 :=
    congrArg (fun g => sheets (fp k) (π/2) g 0) hae.1.symm
  have hβe : β = (wallData L R x).2.addIndex 1 := hae.2.1
  have eb : ∀ t, (sheets (fp k) (3*π/2) β 0).pos t = deck 1 (B0.pos t) := by
    intro t
    change deck 0 (Ray.logPath ⊤ β t) = deck 1 (deck 0 (Ray.logPath ⊤ (wallData L R x).2 t))
    rw [hβe, N27_1.TurnShift.logPath_addIndex]
    simp [deck]
  have ea : ∀ t, (sheets (fp k) (π/2) α 1).pos t = deck 1 (A0.pos t) := by
    intro t
    rw [hA0']
    change deck 1 (Ray.logPath ⊤ α t) = deck 1 (deck 0 (Ray.logPath ⊤ α t))
    simp [deck]
  have hbI : (sheets (fp k) (3*π/2) β 0).I = B0.I := by rw [hβe]; rfl
  have hba : (sheets (fp k) (3*π/2) β 0).arg = B0.arg := by
    change logSecants (sheets (fp k) (3*π/2) β 0).I (sheets (fp k) (3*π/2) β 0).pos =
      logSecants B0.I B0.pos
    rw [hbI, funext eb]
    exact logSecants_deck _ _ _
  have haI : (sheets (fp k) (π/2) α 1).I = A0.I := by rw [hA0']; rfl
  have haa : (sheets (fp k) (π/2) α 1).arg = A0.arg := by
    change logSecants (sheets (fp k) (π/2) α 1).I (sheets (fp k) (π/2) α 1).pos =
      logSecants A0.I A0.pos
    rw [haI, funext ea]
    exact logSecants_deck _ _ _
  have hAl : A0.line := hA0' ▸ hstrip.1
  have hBl : B0.line := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hstrip.2.1
    have e : B0.pos = fun t => deck (-1) ((sheets (fp k) (3*π/2) β 0).pos t) := by
      funext t
      rw [eb]
      simp [deck]
    have hre : ∀ t, (B0.pos t).re = ((sheets (fp k) (3*π/2) β 0).pos t).re := by
      intro t
      rw [eb]
      simp [deck]
    refine ⟨hbI ▸ h1, ?_, ?_, ?_, ?_⟩
    · rw [e]
      unfold deck
      fun_prop
    · intro s t hst
      exact h3 ((eb s).trans ((congrArg (deck 1) hst).trans (eb t).symm))
    · exact h4.congr fun t => (hre t).symm
    · exact h5.congr fun t => (hre t).symm
  set m := shiftLens 1 l with hmdef
  have hmi := incident_turn 1 hBl hAl eb ea hlw.1
  have hmc := calibrated_turn 1 hBl hAl eb ea hbI hba haI haa hlw.1 hlw.2
  have hlv : l.valid := hlw.1.1
  have hmv : m.valid := hmi.1
  have T : RoomPair k α β f m :=
    ⟨hstrip, hup, hdown, hfs.1, hmi, hmc, hfree.1, hfree.2.1, hfree.2.2⟩
  -- the exponential is injective on the gap, and both rooms lie there
  have hfgap := (hdom f hfs.1).1
  have hlift : ∀ u ∈ QuantumZipper.H, m.liftMap u = deck 1 (l.liftMap u) := by
    intro u hu
    change unpack (turnHomeo 1 (l.chart (pt u))) = deck 1 (l.liftMap u)
    rw [(liftMap_mem hlv hu).2, turnHomeo_packed, unpack_packed]
  have hmdom : points m.dom = deck 1 '' points l.dom := rfl
  have hmgap : points m.dom ⊆ N29_1.upSet (Ray.logPath ⊤ α) ∩
      N29_1.downSet (fun t => deck 1 (Ray.logPath ⊤ α t)) := by
    obtain ⟨v, -, hV⟩ := hmi.2.1
    rw [hV]
    refine (connectedComponentIn_subset _ _).trans ?_
    have hB : (sheets (fp k) (3*π/2) β 0).pos = Ray.logPath ⊤ β := by
      funext t
      change deck 0 (Ray.logPath ⊤ β t) = _
      simp [deck]
    change N29_1.upSet (sheets (fp k) (3*π/2) β 0).pos ∩
      N29_1.downSet (fun t => deck 1 (Ray.logPath ⊤ α t)) ⊆ _
    rw [hB]
    exact inter_subset_inter_left _ hupB
  have hexp1 : ∀ v : ℂ, Complex.exp (deck 1 v) = Complex.exp v := by
    intro v
    unfold deck fullTurn
    rw [Complex.exp_add, show ((2 * π : ℝ) : ℂ) * ((1:ℤ):ℂ) * Complex.I = 2 * π * Complex.I by
      push_cast; ring, Complex.exp_two_pi_mul_I, mul_one]
  have hphys : l.physical = Complex.exp '' points m.dom := by
    rw [hmdom, image_image]
    exact image_congr fun v _ => (hexp1 v).symm
  have hproj : ∀ u ∈ QuantumZipper.H, l.project u = Complex.exp (m.liftMap u) := by
    intro u hu
    rw [hlift u hu, hexp1]
    rfl
  -- a point of the plane in `l` is read by `f` in the room of `m`
  have hread : ∀ v ζ : ℂ, Inv f v ζ → v ∈ f.physical → (v ∈ l.physical ↔
      f.liftMap ζ ∈ points m.dom) := by
    intro v ζ hv hvf
    obtain ⟨hζ, he⟩ := hv.1 hvf
    have hin := hfgap (liftMap_mem hfv hζ).1
    rw [hphys]
    constructor
    · rintro ⟨u, hu, hue⟩
      have : u = f.liftMap ζ := hexp (hmgap hu) hin (hue.trans he.symm)
      exact this ▸ hu
    · intro hu
      exact ⟨_, hu, he⟩
  obtain ⟨hof, hside, hmain, hnorm⟩ := hat
  have h0 := (hy 0).1 hfs.2.2
  obtain ⟨hyp, hroom⟩ := pocket_room T hof hside h0.1
    ((hread _ _ (hy 0) hfs.2.2).1 hls.2.2) hmain
  have hpH : points p.dom ⊆ QuantumZipper.H := by
    obtain ⟨v, -, hV⟩ := hof.2.2.2.1
    rw [hV]
    exact (connectedComponentIn_subset _ _).trans sdiff_subset
  -- the points of the list in the pocket are those in `l`
  have hlist : ∀ n, y (n+1) ∈ points p.dom ↔ planeList n ∈ l.physical := by
    intro n
    have hn : Inv f (planeList n) (y (n+1)) := hy (n+1)
    constructor
    · intro hyn
      have hvf : planeList n ∈ f.physical := by
        by_contra hno
        exact hn.2 hno (hpH hyn)
      refine (hread _ _ hn hvf).2 ?_
      rw [← hroom]
      exact mem_image_of_mem _ hyn
    · intro hln
      have hvf : planeList n ∈ f.physical := by
        rw [hphys] at hln
        obtain ⟨u, hu, hue⟩ := hln
        rw [← hroom] at hu
        obtain ⟨v, hv, rfl⟩ := hu
        exact ⟨_, (liftMap_mem hfv (hpH hv)).1, hue⟩
      have h1 := (hread _ _ hn hvf).1 hln
      rw [← hroom] at h1
      obtain ⟨v, hv, hve⟩ := h1
      exact liftMap_injOn hfv (hpH hv) (hn.1 hvf).1 hve ▸ hv
  obtain ⟨ζ, hζ, hζ1, hζe⟩ := hls.2.1
  set j := sInf {i | planeList i ∈ l.physical} with hj
  have hjmem : planeList j ∈ l.physical := by
    rw [← hζe]
    exact ⟨_, (liftMap_mem hlv hζ).1, rfl⟩
  obtain ⟨u, hu, hu1, hue⟩ := hnorm j ((hlist j).2 hjmem) fun i hi hyi =>
    Nat.notMem_of_lt_sInf hi ((hlist i).1 hyi)
  have hju : f.liftMap (localCoord p.chart u) = m.liftMap ζ := by
    rw [hue]
    have hyj := (hlist j).2 hjmem
    have hvf : planeList j ∈ f.physical := by
      by_contra hno
      exact (hy (j+1)).2 hno (hpH hyj)
    refine hexp (hfgap (liftMap_mem hfv (hpH hyj)).1) (hmgap (liftMap_mem hmv hζ).1) ?_
    rw [← hproj ζ hζ, hζe]
    exact ((hy (j+1)).1 hvf).2
  have hchart := pocket_chart T hof hside hroom
    (pocket_bank T hof hside hroom) hu hu1 hζ hζ1 hju
  have hturn := pocket_turn T hof hside hchart
  have hpole : pole ∉ onSphere p.dom := by
    rintro ⟨u, -, hu⟩
    exact OnePoint.coe_ne_infty u hu
  have hconf := N17_2Chart.conformal hpole hof.2.2.2.2.1
  have hfl : ∀ u ∈ QuantumZipper.H, m.liftMap u = f.liftMap (localCoord p.chart u) := by
    intro u hu
    obtain ⟨v, -, hv⟩ := hconf.2.1 hu
    have e : p.chart (pt u) = pt (localCoord p.chart u) := by
      obtain ⟨v, -, hv⟩ := hof.2.2.2.2.1.1.1.1.2.2.1.mapsTo (mem_image_of_mem pt hu)
      change _ = pt (value (p.chart (pt u)))
      rw [← hv]
      rfl
    change unpack (m.chart (pt u)) = unpack (f.chart (pt (localCoord p.chart u)))
    rw [hchart (subset_closure (mem_image_of_mem pt hu)), Function.comp_apply, e]
  refine ⟨?_, ?_, ?_⟩
  · exact hexp.comp (liftMap_injOn hfv) fun u hu => hfgap (liftMap_mem hfv hu).1
  · intro u hu
    rw [hproj u hu, hfl u hu]
    rfl
  · intro u hu
    have h1 : (m.liftMap u).im = (l.liftMap u).im + fullTurn := by
      rw [hlift u hu]
      simp [deck]
    have h2 : m.argument u = l.argument u := rfl
    have h3 := hturn hu
    change (l.liftMap u).im + l.argument u = (f.liftMap (localCoord p.chart u)).im +
      f.argument (localCoord p.chart u) + p.arg u - fullTurn
    simp only at h3
    rw [← hfl u hu, h1, ← h2, h3]
    ring

/-- The geometry of the left pocket at one sample point, for all `0 < k < 4`. -/
theorem mark_sample (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (H : Ω → PlaneField) (γ : Ω → Fin 2 → Ray) (S : Marked k P z h L R H γ)
    (h29_7 : type_of% @IGBlueprint.n29_7) (h29_8 : type_of% @IGBlueprint.n29_8)
    (w : ℂ) (hw : w ≠ z)
    (hm : ∀ᵐ a ∂P.map (rayA γ), ∃ f : Lens, f.based (fp k) (π/2) a ∧ f.scaled ∧ w-z ∈ f.physical) :
    ∀ᵐ x ∂rightEvent k P z h w, ∀ (y : ℕ → ℂ) (p : Pocket),
      let f := markLens k (w-z) (rayA γ x)
      let l := rightLens k z w L R x
      (∀ n, Inv f (pts (w-z) n) (y n)) →
      PocketAt .left p y (f.transit (fp k) (3*π/2) (rayB γ x)) →
        InjOn f.project QuantumZipper.H ∧
          EqOn l.project (f.project ∘ localCoord p.chart) QuantumZipper.H ∧
          EqOn (fun u => (l.liftMap u).im + l.argument u)
            (fun u => (f.liftMap (localCoord p.chart u)).im +
              f.argument (localCoord p.chart u) + p.arg u - fullTurn) QuantumZipper.H := by
  exact (ae_restrict_iff'₀ (right_event k P z h L R H γ S h29_7 h29_8 w hw hm)).2
    (mark_sample_premise k P z h L R H γ S h29_7 h29_8 w hw hm)

end IGBlueprint.Lib.N34_4
