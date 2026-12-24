import IGBlueprint.Lib.S2_N11_4ProtectedDepart
import IGBlueprint.Lib.N50_2FinYBlk
import IGBlueprint.Lib.N11_4TspDep

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-!
# `Pieces` from two smaller statements

The departure clause and, in the middle clause, everything which the Markov property at the gate gives are
proved here.  `MidPiece` asks only for the geometry of the domain after the departure (region, banks,
readings, marks, room at both boxes); `ArrPiece` is the arrival clause as it stands.
-/

namespace IGBlueprint.Lib.N11_4ProtectedStroke

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Protected IGBlueprint.Lib.N11_4Gate

theorem good_zoom {d : ChordData} (hd : d.good) (e : End) (h : ℝ) : (zoomData e h d).good := by
  set a : ℝ := Real.exp (-(e.sign * h)) with ha'
  have ha : 0 < a := Real.exp_pos _
  obtain ⟨hr, ⟨⟨hhalf, hreg, hbij, hcont, hdiff⟩, hext⟩, hsub⟩ := hd
  have D := extended_dil ha
  have hc : Continuous (dilation a) := N17_2Rev.continuous_dilation ha
  have mono : d.f '' half ⊆ half := hsub
  have img : (dilation a ∘ d.f) '' half = dilation a '' (d.f '' half) := image_comp _ _ _
  have inj : InjOn (dilation a) half := D.1.2.2.1.injOn
  have maps : MapsTo (dilation a) half half := D.1.2.2.1.mapsTo
  change d.w.ready ∧ Extended (dilation a ∘ d.f) half ((dilation a ∘ d.f) '' half) ∧
    (dilation a ∘ d.f) '' half ⊆ half
  have sub' : (dilation a ∘ d.f) '' half ⊆ half := by
    rw [img]
    exact (image_mono mono).trans maps.image_subset
  refine ⟨hr, ⟨⟨hhalf, ?_, ?_, hc.comp_continuousOn hcont, ?_⟩, hc.comp_continuousOn hext⟩, sub'⟩
  · have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have hdh : dilation a = (Homeomorph.mulLeft₀ (a : ℂ) haC).onePointCongr := by
      funext q
      induction q using OnePoint.rec <;> rfl
    refine ⟨?_, hhalf.2.image _ (hc.comp_continuousOn hcont)⟩
    rw [img, hdh]
    exact (Homeomorph.mulLeft₀ (a : ℂ) haC).onePointCongr.isOpenMap _ hreg.1
  · exact (inj.mono mono |>.comp hbij.injOn hbij.mapsTo).bijOn_image
  · intro z hz hp
    have hfz : d.f (pt z) ∈ half := hsub (mem_image_of_mem _ hz)
    have hne : d.f (pt z) ≠ pole := fun h => N15_1.pole_notMem_half (h ▸ hfz)
    have e1 : localCoord (dilation a ∘ d.f) =ᶠ[𝓝 z] fun w => (a : ℂ) * localCoord d.f w := by
      have hU : {w : ℂ | pt w ∈ half} ∈ 𝓝 z :=
        (hhalf.1.preimage OnePoint.continuous_coe).mem_nhds hz
      filter_upwards [hU] with w hw
      have hfw : d.f (pt w) ∈ half := hsub (mem_image_of_mem _ hw)
      obtain ⟨y, -, hy⟩ := hfw
      show value (dilation a (d.f (pt w))) = (a : ℂ) * value (d.f (pt w))
      rw [← hy]
      rfl
    exact ((hdiff z hz hne).const_mul _).congr_of_eventuallyEq e1

/-- The geometry of the domain after the departure which the middle comparison asks for. -/
structure MidGeom (J₀ J₁ : Junction) (x : MidChord) (r₀ r₁ : Side → ℝ) (ρ : Side → Sph → ℝ) : Prop where
  region : IsComp (half \ ((⋃ t, (x.c t).trace) ∪ x.P.trace)) x.d.region
  banks : ∀ s, bank x.d.f s ⊆ (x.c (departSide J₀.e s)).trace ∪ x.P.trace
  meets₀ : ((zoomData J₀.e (x.height₀ J₀ .free) x.d).region ∩ (J₀.box .free).F.box.area).Nonempty
  meets₁ : ((zoomData J₁.e (x.height₁ J₁ .free) x.d).region ∩ (J₁.box .free).F.box.area).Nonempty
  readings₀ : ∀ s, ∀ u ∈ s.ray,
    (zoomData J₀.e (x.height₀ J₀ .free) x.d).f (realPt u) ∈ J₀.e.near (-(20 * J₀.L)) →
      (x.d.f (realPt u) ∉ x.P.trace → x.d.w.cum s |u| = r₀ s) ∧
      (x.d.f (realPt u) ∉ ⋃ t, (x.c t).trace → x.d.w.cum s |u| = 0)
  readings₁ : ∀ s, ∀ u ∈ s.ray,
    (zoomData J₁.e (x.height₁ J₁ .free) x.d).f (realPt u) ∈ J₁.e.near (-(20 * J₁.L)) →
      x.d.w.cum s |u| = r₁ s
  off_path : ∀ s, ∀ u ∈ s.ray, x.d.f (realPt u) ∉ x.P.trace → x.d.w.cum s |u| = ρ s (x.d.f (realPt u))
  off_flanks : ∀ s, ∀ u ∈ s.ray, x.d.f (realPt u) ∉ ⋃ t, (x.c t).trace → x.d.w.cum s |u| = 0
  clean₀ : ∀ u ∈ x.d.w.marks, u ≠ 0 →
    (zoomData J₀.e (x.height₀ J₀ .free) x.d).f (realPt u) ∈ J₀.e.near (-(20 * J₀.L)) →
      (zoomData J₀.e (x.height₀ J₀ .free) x.d).f (realPt u) = J₀.e.turn (pt 0) ∨
        (x.d.f (realPt u) ∈ x.P.trace ∧ x.d.f (realPt u) ∉ half)
  clean₁ : J₁.Clean (zoomData J₁.e (x.height₁ J₁ .free) x.d)
  launch_off : (zoomData J₁.e (x.height₁ J₁ .free) x.d).launch ∉ (J₁.box .free).F.box.v

/-- The reading of the walls at a point of the real line. -/
def wallReading (w : Word) (s : Side) (z : Sph) : ℝ := w.cum s ‖value z‖

theorem measurable_wallReading (w : Word) (s : Side) : Measurable (wallReading w s) := by
  refine (?_ : Measurable fun r : ℝ => w.cum s r).comp (measurable_norm.comp N1_1.measurable_value)
  unfold Word.cum
  refine Finset.measurable_sum _ fun i _ => ?_
  exact Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const measurable_const

/-- NAMED STATEMENT: the geometry after the departure, for almost every departure. -/
def MidPiece (k : ℝ) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ J₀ J₁ : Junction, MidChord.Ends J₀ J₁ → J₀.e = .bottom → J₁.e = .top → J₀.p = p → J₀.L = L →
    ∃ Dmin : ℝ, ∀ D₀ D₁ : ℝ, Dmin ≤ D₀ → Dmin ≤ D₁ → p.clearEnds (D₀ - 40*L) → p.clearEnds (D₁ - 40*L) →
      ∀ᵐ u ∂fr k J₀ (base k p) D₀,
        MidGeom J₀ J₁ (xm k J₀ (base k p) rayC D₀ D₁ u) (fun s => (p.protectedWord k).cum s 0)
          (fun s => (p.protectedWord k).total s) (wallReading (p.protectedWord k))

/-- NAMED STATEMENT: the arrival clauses of `ChordAt`, after what the middle gives. -/
def ArrPiece (k : ℝ) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ J₀ J₁ : Junction, MidChord.Ends J₀ J₁ → J₀.e = .bottom → J₁.e = .top → J₀.p = p → J₀.L = L →
    ∃ Dmin : ℝ, ∀ D₀ D₁ : ℝ, Dmin ≤ D₀ → Dmin ≤ D₁ → p.clearEnds (D₀ - 40*L) → p.clearEnds (D₁ - 40*L) →
      (∀ᵐ u ∂fr k J₀ (base k p) D₀,
        (xm k J₀ (base k p) rayC D₀ D₁ u).OK J₀ J₁ .free (fun s => (p.protectedWord k).cum s 0)
            (fun s => (p.protectedWord k).total s) (wallReading (p.protectedWord k))
            (sizeN (p.protectedWord k)) (sizeB (p.protectedWord k)) ∧
          (g₁ k J₀ J₁ (base k p) D₀ D₁ u).good ∧
          (g₁ k J₀ J₁ (base k p) D₀ D₁ u).launch ∉ (box₁ J₁).box.v ∧
          (g₁ k J₀ J₁ (base k p) D₀ D₁ u).goal ∉ (box₁ J₁).box.v) →
      (∀ᵐ u ∂fr k J₀ (base k p) D₀, ∃ Ok : Set Curve, MeasurableSet Ok ∧
        (∀ m ∈ Ok, (xm k J₀ (base k p) rayC D₀ D₁ u).Arc J₀ J₁ .free m ∧
          ArrChord.OK J₁ .free (ya k J₀ J₁ (base k p) rayC D₀ D₁ u m) (fun s => (p.protectedWord k).total s)
            (sizeN (p.protectedWord k)) (sizeB (p.protectedWord k)) ∧
          J₁.nearSlit (h₁ J₁ D₁) ((zoomEnd J₀.e (-(h₀ J₀ D₀)) u).join m) = J₁.nearSlit (h₁ J₁ D₁) m) ∧
        ∀ᵐ μ ∂(sd k J₀ (base k p) D₀ u).law k, ∀ m,
          (xm k J₀ (base k p) rayC D₀ D₁ u).Arc J₀ J₁ .free m → m.Prefix μ → m ∈ Ok) ∧
      ∃ Sa : Set (Curve × Curve), MeasurableSet Sa ∧ ∀ᵐ u ∂fr k J₀ (base k p) D₀, ∀ m,
        ((u, m) ∈ Sa ↔ (xm k J₀ (base k p) rayC D₀ D₁ u).Arc J₀ J₁ .free m)

/-- **`Pieces` from the two smaller statements.** -/
theorem pieces_of {p : Profile} (hp : p.valid) {k : ℝ} (hk : ordinary k) (hmid : MidPiece k p)
    (harr : ArrPiece k p) : Pieces k p := by
  obtain ⟨good, hleg, hdep⟩ := depart_ok hp hk
  set w := p.protectedWord k with hw
  have htot : ∀ s, -2 < w.total s := by
    intro s
    have e : w.total s = w.cum s (((w.atSide s).map fun m => |m.1|).sum) := by
      unfold Word.total Word.cum
      refine Finset.sum_congr rfl fun i _ => (if_pos ?_).symm
      refine List.single_le_sum (fun x hx => ?_) _ (List.mem_map_of_mem (List.get_mem _ i))
      obtain ⟨m, -, rfl⟩ := List.mem_map.1 hx
      exact abs_nonneg _
    rw [e]
    refine hleg.2 s _ (List.sum_nonneg fun x hx => ?_)
    obtain ⟨m, -, rfl⟩ := List.mem_map.1 hx
    exact abs_nonneg _
  refine ⟨good, hleg, rayC, fun s => w.cum s 0, fun s => w.total s, wallReading w, sizeN w, sizeB w,
    fun s => hleg.2 s 0 le_rfl, htot, measurable_wallReading w, ?_⟩
  filter_upwards [hmid, harr, eventually_gt_atTop 0] with L hm ha hL0
  intro J₀ J₁ hE hbot htop hJp hJL
  obtain ⟨Dm, hm⟩ := hm J₀ J₁ hE hbot htop hJp hJL
  obtain ⟨Da, ha⟩ := ha J₀ J₁ hE hbot htop hJp hJL
  refine ⟨max (max Dm Da) (40*L), fun D₀ D₁ h0 h1 c0 c1 => ?_⟩
  have m0 : Dm ≤ D₀ := (le_max_left _ _).trans ((le_max_left _ _).trans h0)
  have m1 : Dm ≤ D₁ := (le_max_left _ _).trans ((le_max_left _ _).trans h1)
  have a0 : Da ≤ D₀ := (le_max_right _ _).trans ((le_max_left _ _).trans h0)
  have a1 : Da ≤ D₁ := (le_max_right _ _).trans ((le_max_left _ _).trans h1)
  have L0 : 40*L ≤ D₀ := (le_max_right _ _).trans h0
  have L1 : 40*L ≤ D₁ := (le_max_right _ _).trans h1
  have dep := hdep J₀ hE.ok₀ hbot hJp D₀ (by linarith) (by rw [hJL]; exact c0)
  refine (fun hmd => ⟨dep, hmd, (ha D₀ D₁ a0 a1 c0 c1 hmd).1, (ha D₀ D₁ a0 a1 c0 c1 hmd).2⟩) ?_
  -- the gate
  set d₀ := base k p with hd₀
  set dd : ChordData := dz J₀ d₀ D₀ with hdd
  set F : BoxData := box₀ J₀ with hF
  have hV : N11_4R.boxValid F J₀.N J₀.H := (hE.ok₀.models.midBox J₀.i).valid
  have hEb : F.box.valid := hV.1
  have dgood : dd.good := good_zoom good _ _
  have hlaunch : dd.launch = pt 0 := by
    have : dd.launch = J₀.e.turn (pt 0) := dep.launch
    rw [this, hbot]
    rfl
  have hgoal : dd.goal = pole := by
    have : dd.goal = J₀.e.turn pole := dep.goal
    rw [this, hbot]
    rfl
  have h0w : dd.launch ∉ F.box.w := by
    rw [hlaunch]
    rintro ⟨z, ⟨hz, -⟩, h⟩
    exact N15_1.pt_notMem_half (z := 0) rfl (hEb.2.2 ⟨z, hz, h⟩)
  have hgw : dd.goal ∉ F.box.w := by
    rw [hgoal]
    rintro ⟨z, ⟨hz, -⟩, h⟩
    exact N15_1.pole_notMem_half (hEb.2.2 ⟨z, hz, h⟩)
  have hZ : IsClosed F.box.w := N11_3Fin.w_closed hEb
  have hZH : F.box.w ⊆ half := fun q hq => hEb.2.2 (image_mono (sep_subset _ _) hq)
  obtain ⟨L', -, -, hae⟩ := gate_markov k hk dd dgood dgood.1 F.box.w hZ hZH h0w hgw
  have hArcs : N11_3Fin.Arcs F.box.w {c | F.front c} := front_arcsR hV
  have mW : Measurable F.box.toW := N11_3Fin.meas_toW hEb
  have hpass : ∀ᵐ c ∂dd.law k, c ∈ F.startEvent → c.through F.box.w ≠ c := by
    filter_upwards [N11_3Fin.ae_ends hk dgood (show dd.w.legal from hleg)] with c hc hs he
    have : (F.box.toW c).finish ∈ F.box.w := hs.2.1
    rw [show F.box.toW c = c from he, hc.2] at this
    exact hgw this
  have hac : fr k J₀ d₀ D₀ ≪ ((dd.law k).restrict
      {c | (c.through F.box.w).finish ∈ F.box.w ∧ c.through F.box.w ≠ c}).map (fun c => c.through F.box.w) := by
    refine Measure.absolutelyContinuous_of_le (Measure.map_mono ?_ mW)
    have hset : (dd.law k).restrict F.startEvent =
        (dd.law k).restrict (F.startEvent ∩ {c | c.through F.box.w ≠ c}) := by
      refine Measure.restrict_congr_set (eventuallyEq_set.2 ?_)
      filter_upwards [hpass] with c hc
      exact ⟨fun hs => ⟨hs, hc hs⟩, fun hs => hs.1⟩
    change (dd.law k).restrict F.startEvent ≤ _
    rw [hset]
    have hsub : F.startEvent ∩ {c : Curve | c.through F.box.w ≠ c} ⊆
        {c : Curve | (c.through F.box.w).finish ∈ F.box.w ∧ c.through F.box.w ≠ c} :=
      fun c hc => ⟨(show F.front (F.box.toW c) from hc.1).2.1, hc.2⟩
    exact Measure.restrict_mono hsub le_rfl
  have hfront : ∀ᵐ u ∂fr k J₀ d₀ D₀, F.front u := by
    refine (ae_map_iff mW.aemeasurable hArcs.meas).2 ?_
    have mS : MeasurableSet F.startEvent := hArcs.meas.preimage mW
    exact (ae_restrict_mem mS).mono fun c hc => hc
  filter_upwards [hac.ae_le hae, hfront, hm D₀ D₁ m0 m1 c0 c1,
    N11_4Tsp.xm_simple hp hk hE.ok₀ rayC D₀ D₁, N11_4Tsp.xm_half hp hk hE.ok₀ rayC D₀ D₁] with u hu hfu hg hs hsh
  obtain ⟨-, ugood, -, -, ulaunch, ugoal, ubd⟩ := hu
  set x : MidChord := xm k J₀ d₀ rayC D₀ D₁ u with hx
  set h : ℝ := h₀ J₀ D₀ with hh
  have xd : x.d = zoomData J₀.e (-h) (gateData k dd F.box.w u) := rfl
  have xP : x.P = zoomEnd J₀.e (-h) u := rfl
  have xgood : x.d.good := good_zoom ugood _ _
  have off : ∀ J : Junction, J.OK → 0 ≤ (J.box .free).off := fun J hJ =>
    mul_nonneg (Nat.cast_nonneg _) hJ.pos.le
  have o0 := off J₀ hE.ok₀
  have o1 := off J₁ hE.ok₁
  have xgoal : x.d.goal = J₁.e.turn (pt 0) := by
    have e1 : J₁.e.turn (pt 0) = pole := by
      rw [htop]
      exact N17_2Ends.exchange_pt_zero
    rw [e1, xd]
    show dilation _ ((gateData k dd F.box.w u).goal) = pole
    rw [ugoal, hgoal]
    rfl
  have g1good : (g₁ k J₀ J₁ d₀ D₀ D₁ u).good := good_zoom xgood _ _
  have g1goal : (g₁ k J₀ J₁ d₀ D₀ D₁ u).goal ∉ (box₁ J₁).box.v := by
    have hV1 : N11_4R.boxValid (box₁ J₁) J₁.N J₁.H := (hE.ok₁.models.midBox J₁.i).valid
    have e : (g₁ k J₀ J₁ d₀ D₀ D₁ u).goal = pole := by
      show dilation _ x.d.goal = pole
      rw [xgoal, htop]
      show dilation _ (exchange (pt 0)) = pole
      rw [N17_2Ends.exchange_pt_zero]
      rfl
    rw [e]
    rintro ⟨z, ⟨hz, -⟩, hzz⟩
    exact N15_1.pole_notMem_half (hV1.1.2.2 ⟨z, hz, hzz⟩)
  refine ⟨?_, g1good, hg.launch_off, g1goal⟩
  exact
    { apart := by
        show 40 * J₀.L ≤ (D₀ + (J₀.box .free).off) + (D₁ + (J₁.box .free).off)
        rw [hJL]
        linarith
      good := xgood
      bounded := ubd _ _ dep.bounded
      path_simple := hs
      path_half := hsh
      tip := by
        rw [xP, zoom_apply, N50_2Fin.LowY.finish_mp (cont_zoom _ _), xd]
        show dilation _ ((gateData k dd F.box.w u).launch) = _
        rw [ulaunch]
      goal := xgoal
      front := by
        show F.front (zoomEnd J₀.e h (zoomEnd J₀.e (-h) u))
        rw [zoom_neg_cancel]
        exact hfu
      flanks₀ := fun t => by
        show (rayC t).trace ∩ _ ⊆ closure t.physicalRay
        exact inter_subset_left.trans (rayC_sub_closure t)
      flanks₁ := fun t => by
        show (rayC t).trace ∩ _ ⊆ closure t.physicalRay
        exact inter_subset_left.trans (rayC_sub_closure t)
      region := hg.region
      banks := hg.banks
      meets₀ := hg.meets₀
      meets₁ := hg.meets₁
      readings₀ := hg.readings₀
      readings₁ := hg.readings₁
      off_path := hg.off_path
      off_flanks := hg.off_flanks
      clean₀ := hg.clean₀
      clean₁ := hg.clean₁ }

end IGBlueprint.Lib.N11_4ProtectedStroke

end
