import IGBlueprint.Lib.N36_2FinWidCod
import IGBlueprint.Lib.N32_3FinAsm
import IGBlueprint.Lib.N32_3Fin
import IGBlueprint.Lib.N4_7Inv
import IGBlueprint.Lib.N43_3FinWord

/-!
# Node 36.2, step `WideStep`: the disk of the future

`rgt_block`: given the walls and the past, the future contour is the image of a chord in the disk of the future. The conditional law
depends only on the walls.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N32_3Fin (ctr Smp)
open IGBlueprint.Lib.N34_5Fin (wls Open34_3)
open IGBlueprint.Lib.N22_1Fin (StdAe)

/-- The chosen chart of the disk on the side `e`. -/
def cht (k : ℝ) (z : ℂ) (w : Walls) (e : Side) : SphereMap := (Classical.epsilon fun l : Lens => l.atWalls k w e ∧ l.scaled).chartAt z

variable {K : ℝ} {z : ℂ} {L R : PlaneField → Ray} {C : Type} [MeasurableSpace C] [StandardBorelSpace C] {q : Curve → C}

/-- The disks of the future, for one field. -/
structure Rgt (K : ℝ) (z : ℂ) (L R : PlaneField → Ray) (h : PlaneField) : Prop where
  ex : ∃ l, Fit (dual K) (L h) (R h) l
  win : ∀ l, Fit (dual K) (L h) (R h) l → l.window z = (ctr (dual K) h).openSide z .right
  strip : ∀ l, Fit (dual K) (L h) (R h) l → StripChart (l.chartAt z) (onSphere ((ctr (dual K) h).openSide z .right)) (pt z) pole
  img : ∀ l, Fit (dual K) (L h) (R h) l → (graphPath K .bare (fld (dual K) z L l h)).map (l.chartAt z) = (ctr (dual K) h).side z .right
  codd : Codd (wls (L h) (R h))

theorem rgt_ae (h3 : Open34_3) (hK : 8 ≤ K) (hE : LensEq K (graphPath K .bare)) (hL : Smp (dual K) z (π / 2) L)
    (hR : Smp (dual K) z (-π / 2) R) : ∀ᵐ h ∂plaw (sd (dual K)), Rgt K z L R h := by
  obtain ⟨hk, hu⟩ := N43_3Fin.dual_flowing hK
  filter_upwards [duo_ae h3 hk hu hL hR, hE z L R ⟨hL, hR⟩] with h D e
  have s := D.one
  refine ⟨s.1, fun l hl => (s.2 l hl.1).1, fun l hl => (s.2 l hl.1).2.1, fun l hl => ?_, D.codd.1⟩
  obtain ⟨-, -, h1, h2, -⟩ := s.2 l hl.1
  rw [← e l hl]
  have h5 : l.inCoordinates z ((ctr (dual K) h).side z .right) (l.traversalOf z ((ctr (dual K) h).side z .right)) :=
    Classical.epsilon_spec h1.2.2.2.exists
  exact h5.2.2.2.trans h2

theorem Rgt.chosen {h : PlaneField} (r : Rgt K z L R h) :
    StripChart (cht (dual K) z (wls (L h) (R h)) .right) (onSphere ((ctr (dual K) h).openSide z .right)) (pt z) pole :=
  r.strip _ (Classical.epsilon_spec r.ex)

theorem Rgt.disk {h : PlaneField} (r : Rgt K z L R h) {w : ℂ} (hw : w ∈ points ((ctr (dual K) h).openSide z .right)) :
    Fit (dual K) (L h) (R h) (diskAt (dual K) (wls (L h) (R h)) .right (w - z)) := by
  obtain ⟨l, hl⟩ := r.ex
  have h1 : w ∈ points (l.window z) := by rw [r.win l hl]; exact hw
  obtain ⟨x, hx, hxw⟩ := interior_subset h1
  have h2 : w - z ∈ l.physical := by rw [← hxw]; simpa using hx
  have h3 := Classical.epsilon_spec (p := fun l : Lens => l.atWalls (dual K) (wls (L h) (R h)) .right ∧ l.scaled ∧ w - z ∈ l.physical)
    ⟨l, hl.1, hl.2, h2⟩
  exact ⟨h3.1, h3.2.1⟩

theorem pole_out (U : Window) : pole ∉ onSphere U := by
  rintro ⟨x, -, hx⟩
  exact OnePoint.coe_ne_infty x hx

/-- **The two sides are read from the walls.** -/
theorem read_open (hK : 8 ≤ K) (hL : Smp (dual K) z (π / 2) L) (hR : Smp (dual K) z (-π / 2) R) (e : Side) :
    Recovers (plaw (sd (dual K))) (fun h => wls (L h) (R h)) (fun h => (ctr (dual K) h).openSide z e) := by
  obtain ⟨hk, -⟩ := N43_3Fin.dual_flowing hK
  exact (N32_3Fin.n32_3 (dual K) (plaw (sd (dual K))) z id L R hk (isProb_plaw (good hk)) hL hR).2.2.2.2.1 e

theorem read_side (hK : 8 ≤ K) (hL : Smp (dual K) z (π / 2) L) (hR : Smp (dual K) z (-π / 2) R) (e : Side) :
    AEMeasurable (fun h => (ctr (dual K) h).side z e) (plaw (sd (dual K))) := by
  obtain ⟨hk, -⟩ := N43_3Fin.dual_flowing hK
  obtain ⟨-, M, -, -, h⟩ := (N32_3Fin.n32_3 (dual K) (plaw (sd (dual K))) z id L R hk (isProb_plaw (good hk)) hL hR).2.2.2.2
  obtain ⟨h1, f, hf, h2⟩ := (h e).1
  exact ⟨fun x => f (h1.mk _ x), hf.comp h1.measurable_mk, by filter_upwards [h1.ae_eq_mk, h2] with x a b; rw [← a]; exact b.symm⟩

/-- The event that the disk contains `w` is an event of the walls. -/
theorem open_event (hK : 8 ≤ K) (hL : Smp (dual K) z (π / 2) L) (hR : Smp (dual K) z (-π / 2) R) (w : ℂ) :
    ∃ B : Set Walls, MeasurableSet B ∧ (∀ᵐ h ∂plaw (sd (dual K)), w ∈ points ((ctr (dual K) h).openSide z .right) ↔ wls (L h) (R h) ∈ B) ∧
      NullMeasurableSet {h | w ∈ points ((ctr (dual K) h).openSide z .right)} (plaw (sd (dual K))) := by
  obtain ⟨h1, ψ, hψ, hψe⟩ := read_open hK hL hR .right
  have hm : MeasurableSet {V : Window | w ∈ points V} := by
    simpa only [singleton_subset_iff] using N4_7Inv.measurableSet_compact_sub (isCompact_singleton (x := w))
  have he : ∀ᵐ h ∂plaw (sd (dual K)), w ∈ points ((ctr (dual K) h).openSide z .right) ↔ wls (L h) (R h) ∈ ψ ⁻¹' {V : Window | w ∈ points V} := by
    filter_upwards [hψe] with h hh
    show _ ↔ w ∈ points (ψ (wls (L h) (R h)))
    rw [hh]
  exact ⟨_, hψ hm, he, (h1.nullMeasurableSet_preimage (hψ hm)).congr (he.mono fun h hh => (propext hh).symm)⟩

/-- The image of the field in the chart of the walls. -/
def psh (K : ℝ) (z : ℂ) (φ : Walls → Window × SphereMap × ℝ) (a : Walls × C) (T : HField) : Curve := (ngr K T).map (rdc z (φ a.1))

omit [StandardBorelSpace C] in
theorem psh_aem (hK : 0 < K) {φ : Walls → Window × SphereMap × ℝ} (hφ : Measurable φ) {μ : Measure (Walls × C)} [IsFiniteMeasure μ]
    (hc : ∀ᵐ a ∂μ, ContinuousOn (rdc z (φ a.1)) (closure half)) :
    AEMeasurable (Function.uncurry (psh K z φ)) (μ.prod (plainHeights (dual (dual K))).law) := by
  have hp := N34_5FinDsk.prob_plain (dual K)
  refine N42_1Fin.aemeasurable_mapCurve (F := fun y : (Walls × C) × HField => rdc z (φ y.1.1)) (c := fun y => ngr K y.2)
    (Measure.quasiMeasurePreserving_fst.ae hc) (fun p _ => ?_) ((meas_ngr hK).comp measurable_snd).aemeasurable
    (Measure.quasiMeasurePreserving_snd.ae (trace_ngr hK))
  exact ((meas_rdc z p).comp (hφ.comp (measurable_fst.comp measurable_fst))).aemeasurable

/-- **The disk of the future, on the event that it contains `w`.** -/
theorem rgt_cell (h3 : Open34_3) (hK : 8 ≤ K) (hE : LensEq K (graphPath K .bare)) (hL : Smp (dual K) z (π / 2) L)
    (hR : Smp (dual K) z (-π / 2) R) (hq : Measurable q) (w : ℂ) :
    Given ((plaw (sd (dual K))).restrict {h | w ∈ points ((ctr (dual K) h).openSide z .right)})
      (fun h => (wls (L h) (R h), q ((ctr (dual K) h).side z .left))) (fun h => (ctr (dual K) h).side z .right)
      fun a => chordIn (cht (dual K) z a.1 .right) K .bare := by
  obtain ⟨hk, hu⟩ := N43_3Fin.dual_flowing hK
  have hK0 : 0 < K := by linarith
  have hP := isProb_plaw (good hk)
  obtain ⟨-, -, -, hEm⟩ := open_event hK hL hR w
  have hc := (h3 (dual K) (plaw (sd (dual K))) z id L R hk.1 hu hP hL hR).2 w
  set E := {h | w ∈ points ((ctr (dual K) h).openSide z .right)} with hEd
  set Q := (plaw (sd (dual K))).restrict E with hQ
  obtain ⟨⟨-, φ, hφ, hφe⟩, -, hG⟩ := hc
  have hr : ∀ᵐ h ∂Q, Rgt K z L R h ∧ h ∈ E := (ae_restrict_of_ae (rgt_ae h3 hK hE hL hR)).and (ae_restrict_mem₀ hEm)
  have hp := N34_5FinDsk.prob_plain (dual K)
  have hG1 := given_less hG (g := fun a => (a.1, q a.2.1)) (measurable_fst.prodMk (hq.comp (measurable_fst.comp measurable_snd)))
  let D : PlaneField → Lens := fun h => diskAt (dual K) (wls (L h) (R h)) .right (w - z)
  let A : PlaneField → Walls × C := fun h => (wls (L h) (R h), q ((ctr (dual K) h).side z .left))
  have hG2 : Given Q A (fun h => raw (dual K) z L (D h) h) fun _ => (plainHeights (dual (dual K))).law := hG1
  have hD : ∀ᵐ h ∂Q, Fit (dual K) (L h) (R h) (D h) ∧ EqOn (rdc z (φ (wls (L h) (R h)))) ((D h).chartAt z) (closure half) := by
    filter_upwards [hr, hφe] with h h1 h2
    refine ⟨h1.1.disk h1.2, ?_⟩
    have h2 : φ (wls (L h) (R h)) = (D h).chartCode := h2
    rw [h2]
    exact rdc_code _ z
  have hstd : StdAe Q := by
    obtain ⟨S, i1, i2, c, d, a1, a2, a3⟩ := N32_3Fin.std_plaw (dual K)
    exact ⟨S, i1, i2, c, d, a1, a2, ae_restrict_of_ae a3⟩
  have hZ : AEMeasurable (fun h => wls (L h) (R h)) Q := (read_open hK hL hR .right).1.mono_measure Measure.restrict_le_self
  have hS : AEMeasurable (fun h => q ((ctr (dual K) h).side z .left)) Q :=
    hq.comp_aemeasurable ((read_side hK hL hR .left).mono_measure Measure.restrict_le_self)
  have hcd : ∀ᵐ h ∂Q, Codd (wls (L h) (R h)) := hr.mono fun _ h => h.1.codd
  have hcont : ∀ᵐ a ∂Q.map A, ContinuousOn (rdc z (φ a.1)) (closure half) := by
    refine wal_ae hstd hZ hS hcd ?_
    filter_upwards [hr, hD] with h h1 h2
    exact (h1.1.strip _ h2.1).1.1.2.congr h2.2
  have htr : ∀ᵐ h ∂Q, (ngr K (raw (dual K) z L (D h) h)).trace ⊆ closure half := by
    refine ae_of_ae_map (f := fun h => (A h, raw (dual K) z L (D h) h)) (p := fun y => (ngr K y.2).trace ⊆ closure half)
      (hG2.1.prodMk hG2.2.1) ?_
    rw [law_const hG2]
    exact Measure.quasiMeasurePreserving_snd.ae (trace_ngr hK0)
  refine N14_1.given_kernel_congr (RMk.given_congr (given_push' hG2 (psh_aem hK0 hφ hcont)) (Eventually.of_forall fun _ => rfl) ?_) ?_
  · filter_upwards [hr, hD, htr] with h h1 h2 h3
    rw [← h1.1.img _ h2.1]
    exact N17_2Chart.map_congr h3 h2.2
  · refine wal_ae hstd hZ hS hcd ?_
    filter_upwards [hr, hD] with h h1 h2
    exact law_img hK0 (pole_out _) (h1.1.strip _ h2.1) h1.1.chosen h2.2

/-- **The disk of the future**, given the walls and the past. -/
theorem rgt_block (h3 : Open34_3) (hK : 8 ≤ K) (hE : LensEq K (graphPath K .bare)) (hL : Smp (dual K) z (π / 2) L)
    (hR : Smp (dual K) z (-π / 2) R) (hq : Measurable q) :
    Given (plaw (sd (dual K))) (fun h => (wls (L h) (R h), q ((ctr (dual K) h).side z .left))) (fun h => (ctr (dual K) h).side z .right)
      fun a => chordIn (cht (dual K) z a.1 .right) K .bare := by
  obtain ⟨hk, -⟩ := N43_3Fin.dual_flowing hK
  have hP := isProb_plaw (good hk)
  choose B hB hBe hBn using fun j : ℕ => open_event hK hL hR (TopologicalSpace.denseSeq ℂ j)
  refine given_cover (E := fun j => {h | TopologicalSpace.denseSeq ℂ j ∈ points ((ctr (dual K) h).openSide z .right)})
    (A := fun j => {a : Walls × C | a.1 ∈ B j}) (fun j => measurable_fst (hB j)) hBn hBe ?_ fun j => rgt_cell h3 hK hE hL hR hq _
  filter_upwards [rgt_ae h3 hK hE hL hR] with h hh
  have h1 : (points ((ctr (dual K) h).openSide z .right)).Nonempty := by
    obtain ⟨l, hl⟩ := hh.ex
    have h2 := (hh.strip l hl).1.1.1.2.2.1.mapsTo (show pt Complex.I ∈ half from ⟨Complex.I, show (0 : ℝ) < Complex.I.im by simp, rfl⟩)
    obtain ⟨x, hx, -⟩ := h2
    exact ⟨x, hx⟩
  obtain ⟨x, hx, j, rfl⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).inter_open_nonempty _ (TopologicalSpace.Opens.isOpen _) h1
  exact ⟨j, hx⟩

end IGBlueprint.Lib.N36_2Fin
