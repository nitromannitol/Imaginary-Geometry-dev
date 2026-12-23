import IGBlueprint.Lib.N53_1FinCRaw
import IGBlueprint.Lib.N53_1FinCStp
import IGBlueprint.Lib.N53_1FinERch
import IGBlueprint.Lib.N48_3FinCelDet

/-!
# Node 53.1, `CutStep` at one field

`Cfg`: the filling path and the strip path of one field, through the same cells. `ext_iff`: the exterior of a cut in the half-plane is the component of the
pole. `Cfg.spec`: at a label in the band the clauses of the marked cut and of the domain at zero hold.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real Classical

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N36_2Fin (Prj Sv Past exists_cell isClosed_past sv_empty)
open IGBlueprint.Lib.N48_2Fin (Cut Ex Ex_comp)
open IGBlueprint.Lib.N51_1Fin.Tre (trace_past)
open IGBlueprint.Lib.N29_5Fin (lt pk packed_eq unpack_pk)

variable {K : ℝ} {G : HGraph} {p : Seed} {h : PlaneField} {T : Set Lens} {φ ψ : Lens → ℝ → ℝ} {S S' : ℝ → ℂ} {q : Lens → ℝ → ℝ} {l : Lens} {u : ℂ}

theorem ext_iff {A : Curve} (hA : Cut A) {w : ℂ} : w ∈ A.halfCut.exterior 1 ↔ pt w ∈ Sv A.trace pole := by
  have hp : pole ∉ A.trace := fun h => (hA.sub h).2 rfl
  have key : ∀ {w : ℂ}, w ∈ H → pt w ∉ A.trace → (w ∈ Ex A ↔ pt w ∈ Sv A.trace pole) := fun {w} hw hn => by
    have h1 := N48_3Fin.det_iff hA hw hn
    have h2 : pt w ∈ half \ A.trace := ⟨⟨w, hw, rfl⟩, hn⟩
    unfold Curve.detachedAt Curve.offCell at h1
    unfold Sv activeRegion
    rw [ite_eq_right hp]
    constructor
    · intro h3
      refine ⟨h2, ?_⟩
      by_contra h4
      exact h1.1 ⟨h2, h4⟩ h3
    · intro h3
      by_contra h4
      exact (h1.2 h4).2 h3.2
  constructor
  · intro h1
    obtain ⟨z, hz⟩ := Ex_comp hA
    have h2 : w ∈ H \ (N48_2Fin.vp A).track 1 := by
      have h1' : w ∈ Ex A := h1
      rw [hz] at h1'; exact connectedComponentIn_subset _ _ h1'
    exact (key h2.1 fun h3 => h2.2 (hA.mem_track.2 h3)).1 h1
  · intro h1
    obtain ⟨⟨w', hw, e⟩, h3⟩ := sv_off h1
    cases OnePoint.coe_injective e
    exact (key hw h3).2 h1

/-- The filling path and the strip path of one field. -/
structure Cfg (K : ℝ) (G : HGraph) (p : Seed) (h : PlaneField) (T : Set Lens) (φ ψ : Lens → ℝ → ℝ) (S S' : ℝ → ℂ) (q : Lens → ℝ → ℝ) : Prop where
  shape : sectorShape K p (sectorWalls p h)
  pq : p.q = dual K
  era : Era p (sectorWalls p h) T (cel K G p h) (crd K p h) φ ψ S S' q
  occ : ∀ l ∈ T, l.occupied p (sectorWalls p h) ∧ l.scaled
  stp : lowStrip K p h = strip S'
  fil : ∀ l ∈ T, (cel K G p h l).fillsBefore half pole
  cut : ∀ l ∈ T, ∀ t ∈ Ioo (0:ℝ) 1, Cut ((crd K p h l).part 0 t)

namespace Cfg

variable (C : Cfg K G p h T φ ψ S S' q)
include C

/-- A lens of the same component gives the same cell. -/
theorem same {L : Lens} (h1 : L.occupied p (sectorWalls p h)) (h2 : L.scaled) : ∃ l ∈ T, points l.dom = points L.dom ∧ l.exit = L.exit ∧
    (L.gapGraph K p h).1 = crd K p h l ∧ EqOn L.chart l.chart (closure half) := by
  have R := C.era.one
  obtain ⟨l, hl, e⟩ := R.all L h1.1
  obtain ⟨-, e2, e3⟩ := R.str.twin h1.1 (R.inc l hl) e
  obtain ⟨g1, g2⟩ := gapChord_same C.shape.2.2.2.1 R.str.la R.str.lc C.shape.1.1 (R.inc l hl) (C.occ l hl).1.2 (C.occ l hl).2 h1.1 h1.2 h2 e e2 e3 p h
  refine ⟨l, hl, e, e3, ?_, fun x hx => (g2 hx).symm⟩
  show graphPath K (criticalPair K) (signedIn p.q (shift (L.field p 0 h) (π * chi p.q))) = _
  rw [← g1, C.pq]; rfl

theorem exists_lens (hu : u ∈ sectorInterior p (sectorWalls p h)) :
    ∃ L : Lens, L.occupied p (sectorWalls p h) ∧ L.scaled ∧ u ∈ points L.dom := by
  obtain ⟨L, h1, h2, h3⟩ := C.shape.2.2.2.2.1 _ ⟨u, hu, rfl⟩
  exact ⟨L, h1, h2, by rw [h3]; exact mem_connectedComponentIn hu⟩

/-- **The component of zero at the stop of the chord**, seen in the cell. -/
theorem cell_iff (hl : l ∈ T) {σ : ℝ} (hσ : σ ∈ Ico (0:ℝ) 1) {ζ : Sph} (hζ : ζ ∈ half) :
    im l ζ ∈ Zc (Phy S' (ψ l σ)) ↔ ζ ∈ Sv (Past (crd K p h l) σ) pole := by
  have R := C.era.two
  have hσI := Ico_subset_Icc_self hσ
  refine ⟨fun h1 => ?_, fun h1 => rest_in R hl hσ h1⟩
  have hE : im l '' Past (crd K p h l) σ ⊆ Phy S' (ψ l σ) := by
    rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    have hrI : r ∈ Icc (0:ℝ) 1 := ⟨hr.1, hr.2.trans hσ.2.le⟩
    exact .inr ⟨ψ l r, (R.mono l hl).monotoneOn hrI hσI hr.2, im_run R hl hrI⟩
  by_contra hn
  by_cases hP : ζ ∈ Past (crd K p h l) σ
  · exact zc_sub _ h1 (hE ⟨_, hP, rfl⟩)
  · obtain ⟨D, k1, -, k3, k4, -, k6⟩ := pocket (R.ch l hl) hσI hζ hP hn
    exact disjoint_left.1 (cut_phys R C.era.inj hl k1 k4 k6 hE) ⟨_, k3, rfl⟩ h1

/-- **The clauses at a label.** -/
theorem spec (hu : u ∈ sectorInterior p (sectorWalls p h)) (huni : ∀ x, Complex.exp (S x) = Complex.exp u → S x = u)
    (hoff : ∀ l : Lens, l.occupied p (sectorWalls p h) → l.scaled → ∀ w ∈ H, Complex.exp (l.liftMap w) = Complex.exp u → pt (-w⁻¹) ∉ (crd K p h l).trace)
    (hpas : passed G ⟨K, p, h, u⟩ = (Curve.ofFun (estp S)).through {pt (Complex.exp u)}) :
    chordPart ⟨K, p, h, u⟩ ∧ domPart G ⟨K, p, h, u⟩ := by
  set c : ThinCut := ⟨K, p, h, u⟩ with hc
  have R := C.era.one
  have R' := C.era.two
  obtain ⟨L1, L2, L3⟩ : c.l.occupied p (sectorWalls p h) ∧ c.l.scaled ∧ u ∈ points c.l.dom := Classical.epsilon_spec (C.exists_lens hu)
  set L := c.l with hL
  obtain ⟨l, hl, e1, e2, e3, e4⟩ := C.same L1 L2
  have hv := (R.inc l hl).1
  -- the label in the half-plane
  have hul : u ∈ points l.dom := by rw [e1]; exact L3
  obtain ⟨x, hx, ex⟩ : ∃ x ∈ half, L.chart (exchange x) = packed u := by
    obtain ⟨y, hy, ey⟩ := hv.1.2.2.1.surjOn ⟨u, hul, rfl⟩
    have h1 : l.chart y ∈ packed '' points l.dom := hv.2.1 hy
    obtain ⟨z, hz, ez⟩ := h1
    have h2 : z = u := by
      have h3 : unpack (l.chart y) = u := OnePoint.coe_injective ey
      rw [← ez, packed_eq, unpack_pk] at h3; exact h3
    refine ⟨exchange y, N17_2Raw.mapsTo_exchange_half hy, ?_⟩
    rw [N3_2.exchange_exchange, e4 (subset_closure hy), ← ez, h2]
  obtain ⟨hq1, hq2⟩ : InverseOn c.C half (packed u) ∈ half ∧ L.chart (exchange (InverseOn c.C half (packed u))) = packed u :=
    Classical.epsilon_spec (p := fun x => x ∈ half ∧ c.C x = packed u) ⟨x, hx, ex⟩
  obtain ⟨q₀, hq₀, eq₀⟩ := hq1
  have eq : c.q = q₀ := by show value (InverseOn c.C half (packed u)) = q₀; rw [← eq₀]; rfl
  have hqh : pt q₀ ∈ half := ⟨q₀, hq₀, rfl⟩
  rw [← eq₀, e4 (exch_closure (subset_closure hqh))] at hq2
  have hlim : unpack (l.chart (exchange (pt q₀))) = u := by rw [hq2, packed_eq, unpack_pk]
  have echord : c.chord = crd K p h l := e3
  -- the chord misses the label
  have hoq : pt q₀ ∉ (crd K p h l).trace := by
    have h1 := hoff l (C.occ l hl).1 (C.occ l hl).2 (-q₀⁻¹) (exch_H hq₀).1 (by
      show Complex.exp (unpack (l.chart (pt (-q₀⁻¹)))) = _
      rw [← (exch_H hq₀).2, hlim])
    rwa [inv_neg, inv_inv, neg_neg] at h1
  have Lb : Lab (cel K G p h l) (crd K p h l) (q l) q₀ := ⟨R'.ch l hl, C.era.prj l hl, C.fil l hl, C.era.full l hl, hq₀, hoq⟩
  set σ := (crd K p h l).loses q₀ with hσd
  have hσ := Lb.stop_spec.1
  have estop : c.stop = σ := by show c.chord.loses c.q = _; rw [echord, eq]
  have ecut : c.cut = (crd K p h l).part 0 σ := by show c.chord.part 0 c.stop = _; rw [echord, estop]
  obtain ⟨b1, b2⟩ := Lb.born
  -- the raw path
  have eX : c.X = strip S' := C.stp
  have eraw : c.raw = ((strip S').through {l.exit}).join (((crd K p h l).part 0 σ).map (l.chart ∘ exchange)) := by
    show (c.X.through {L.exit}).join (c.cut.map (L.chart ∘ exchange)) = _
    rw [eX, ecut, ← e2]
    congr 1
    refine N17_2Chart.map_congr subset_rfl fun y hy => ?_
    refine e4 (exch_closure ((R'.ch l hl).sub ?_))
    rw [trace_past _ (Ioo_subset_Icc_self hσ)] at hy
    obtain ⟨r, hr, rfl⟩ := hy
    exact ⟨r, ⟨hr.1, hr.2.trans hσ.2.le⟩, rfl⟩
  obtain ⟨r1, r2⟩ := raw_eq R' hl hσ
  rw [← eraw, ← phy_eq] at r2
  -- the first visit
  obtain ⟨s, hs, es, hf⟩ := Lb.exists_first
  have hQ := Lb.first hs es hf
  have hSs : S (φ l s) = u := by rw [R.path l hl s hs]; show unpack (l.chart (exchange ((cel K G p h l).run s))) = u; rw [es, hlim]
  have hmin : ∀ x, S x = u → φ l s ≤ x := fun x hx => by
    obtain ⟨r, hr, rfl⟩ := Run.time_lens R hl (by rw [hx]; exact hul)
    have hrI := Ioo_subset_Icc_self hr
    refine (R.mono l hl).monotoneOn hs hrI ?_
    by_contra h1
    refine hf r ⟨hrI.1, not_le.1 h1⟩ ?_
    rw [R.path l hl r hrI] at hx
    exact lf_inj R hl ((R.ch l hl).sub ⟨r, hrI, rfl⟩) (subset_closure hqh) (hx.trans hlim.symm)
  have hcE := estp_cont R.cS R.top R.bot
  have hsv : estp S (Real.sigmoid (φ l s)) = pt (Complex.exp u) := by rw [estp_mid S (sig_mem _), lt_sig, hSs]
  have hsI : Real.sigmoid (φ l s) ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self (sig_mem _)
  have efst : fst (estp S) (pt (Complex.exp u)) = Real.sigmoid (φ l s) := by
    refine le_antisymm (fst_le hsI hsv) ?_
    obtain ⟨g1, g2⟩ := fst_mem hcE ⟨_, hsI, hsv⟩
    obtain ⟨g3, g4⟩ := estp_inner g1 g2 (Complex.exp_ne_zero u)
    rw [← sig_lt g3]
    exact Real.sigmoid_monotone (hmin _ (huni _ g4))
  have etr : (passed G c).trace = Phy S (φ l s) := by
    rw [hpas, through_eq hcE ⟨_, hsI, hsv⟩ (by rw [estp_zero]; exact fun h => OnePoint.infty_ne_coe _ h), efst,
      scale_trace hcE ⟨(sig_mem _).1, hsI.2⟩, phy_eq]
  have eZ : zeroComponent (passed G c).trace = Zc (Phy S' (ψ l σ)) := by
    rw [etr]
    show Zc (Phy S (φ l s)) = _
    rw [C.era.zc_eq, C.era.toTwo.ck_cell hl hs, hQ]
  set Z := Zc (Phy S' (ψ l σ)) with hZ
  have oZ : IsOpen Z := zc_open (phy_closed R' _)
  have edom : points (dom G c) = pt ⁻¹' Z := by
    show interior (pt ⁻¹' zeroComponent (passed G c).trace) = _
    rw [eZ]; exact (oZ.preimage OnePoint.continuous_coe).interior_eq
  -- the image of the exterior
  have eC : ∀ {w : ℂ}, w ∈ H → pt (localCoord (expPacked ∘ c.C) w) = im l (pt w) ∧ localCoord (expPacked ∘ c.C) w ∈ L.physical := fun {w} hw => by
    have hwh : pt w ∈ half := ⟨w, hw, rfl⟩
    have h1 : exchange (pt w) ∈ half := N17_2Raw.mapsTo_exchange_half hwh
    obtain ⟨z, hz, ez⟩ := hv.2.1 h1
    have h2 : (expPacked ∘ c.C) (pt w) = pt (Complex.exp z) := by
      show expPacked (L.chart (exchange (pt w))) = _
      rw [e4 (subset_closure h1), ← ez, packed_eq, N34_5FinPrj.expPacked_pk]
    have h3 : im l (pt w) = pt (Complex.exp z) := by unfold im; rw [← ez, packed_eq, unpack_pk]
    have h4 : localCoord (expPacked ∘ c.C) w = Complex.exp z := by
      show value ((expPacked ∘ c.C) (pt w)) = _
      rw [h2]; rfl
    rw [h4, h3]
    exact ⟨rfl, z, by rw [← e1]; exact hz, rfl⟩
  refine ⟨⟨L1, L2, L3, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [eq]; exact hq₀
  · rw [estop]; exact hσ
  · rw [eq, echord]; exact hoq
  · rw [ecut, eq]; exact b1
  · rw [ecut, eq, estop, echord]; exact b2
  · rw [eX, eraw]; exact r1
  · have hcut := C.cut l hl σ hσ
    have hex : ∀ w : ℂ, w ∈ c.cut.halfCut.exterior 1 ↔ pt w ∈ Sv (Past (crd K p h l) σ) pole := fun w => by
      rw [ecut, ext_iff hcut, trace_past _ (Ioo_subset_Icc_self hσ)]
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      have h1 := (hex w).1 hw
      obtain ⟨w', hw', e⟩ := (sv_off h1).1
      cases OnePoint.coe_injective e
      refine ⟨(eC hw').2, ?_⟩
      rw [edom, mem_preimage, (eC hw').1]
      exact (C.cell_iff hl (Ioo_subset_Ico_self hσ) (sv_off h1).1).2 h1
    · rintro ⟨⟨z', hz', rfl⟩, h2⟩
      have hz'l : z' ∈ points l.dom := by rw [e1]; exact hz'
      obtain ⟨y, hy, ey⟩ := hv.1.2.2.1.surjOn ⟨z', hz'l, rfl⟩
      obtain ⟨w, hw, ew⟩ : exchange y ∈ half := N17_2Raw.mapsTo_exchange_half hy
      have h3 : im l (pt w) = pt (Complex.exp z') := by
        unfold im
        rw [show pt w = exchange y from ew, N3_2.exchange_exchange, show unpack (l.chart y) = z' from OnePoint.coe_injective ey]
      rw [edom, mem_preimage, ← h3] at h2
      refine ⟨w, (hex w).2 ((C.cell_iff hl (Ioo_subset_Ico_self hσ) ⟨w, hw, rfl⟩).1 h2), ?_⟩
      exact OnePoint.coe_injective ((eC hw).1.trans h3)
  · show Zc (c.raw.map expPacked).trace = pt '' points (dom G c)
    rw [r2, edom, image_preimage_eq_of_subset]
    intro y hy
    induction y using OnePoint.rec with
    | infty => exact absurd (.inl rfl) (zc_sub _ hy)
    | coe w => exact ⟨w, rfl⟩

end Cfg

end IGBlueprint.Lib.N53_1Fin
