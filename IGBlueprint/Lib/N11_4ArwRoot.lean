import IGBlueprint.Lib.N11_4ArwTwin
import IGBlueprint.Lib.N11_4ArwChd

/-!
# Node 11.4: the arrival at the shapes `redraw` and `walk s` from its parts

`designOnW_of_steps` is the assembly for a junction with `Fit` and `Arcs`; `designAtW_redraw_of_steps` and `designAtW_walk_of_steps` are the
two shapes; `arrivalLocal_of_steps` joins them with the shape `free`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Arw

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Arv
open IGBlueprint.Lib.N11_4Rdg (bar flk shoreOf)
open IGBlueprint.Lib.N11_4Wlk (Fit twin twin_fit fit_of_ok)

variable {J : Junction} {Z : Set Sph} {r : Side → ℝ} {k : Key} {U : Set Sph} {a : ChordData} {b ℓ m : Side → ℝ}

theorem ChartA.pos (C : ChartA J Z r k U a b ℓ m) (s : Side) : 0 < b s := (C.order s).1.trans_le (C.order s).2.1

theorem ChartA.abs_mark (C : ChartA J Z r k U a b ℓ m) (s : Side) : |s.sign * b s| = b s := by
  have := C.pos s
  cases s <;> simp [Side.sign, abs_of_pos this]

/-- From its mark on a side reads the weight. -/
theorem ChartA.read (C : ChartA J Z r k U a b ℓ m) {s : Side} {y : ℝ} (h : b s ≤ y) : a.w.cum s y = r s := by
  rw [cum_eq, C.word s]
  simp [C.abs_mark s, h]

/-- Before its mark a side reads nothing. -/
theorem ChartA.read_zero (C : ChartA J Z r k U a b ℓ m) {s : Side} {y : ℝ} (h : y < b s) : a.w.cum s y = 0 := by
  rw [cum_eq, C.word s]
  simp [C.abs_mark s, not_le.2 h]

theorem ChartA.bounded (C : ChartA J Z r k U a b ℓ m) : a.bounded 1 (|r .left| + |r .right| + 1) := by
  intro s
  have h1 : |r s| ≤ |r .left| + |r .right| + 1 := by
    cases s
    · linarith [abs_nonneg (r .right)]
    · linarith [abs_nonneg (r .left)]
  refine ⟨by rw [C.word s]; simp, fun y _ => ?_⟩
  rcases lt_or_ge y (b s) with h | h
  · rw [C.read_zero h, abs_zero]; positivity
  · rwa [C.read h]

theorem ChartA.legal (C : ChartA J Z r k U a b ℓ m) (hr : ∀ s, -2 < r s) : a.w.legal := by
  refine ⟨C.good.1.1, fun s y _ => ?_⟩
  rcases lt_or_ge y (b s) with h | h
  · rw [C.read_zero h]; norm_num
  · rw [C.read h]; exact hr s

theorem ChartA.one (C : ChartA J Z r k U a b ℓ m) : a.w.atMostOne := by
  rintro s x ⟨⟨w, hw⟩, -⟩ y ⟨⟨w', hw'⟩, -⟩
  rw [C.word s] at hw hw'
  simp only [List.mem_singleton, Prod.mk.injEq] at hw hw'
  exact hw.1.trans hw'.1.symm

theorem fit_point (hJ : Fit J) : (J.box .redraw).F.point = J.e.turn (pt 0) :=
  congrArg (fun e => End.turn e (pt 0)) hJ.box.side

theorem isClosed_gcut (J : Junction) (k : Key) : IsClosed (gcut J k) := by
  have := finite_side
  refine (((OnePoint.isOpenEmbedding_coe.isOpenMap _ N1_1.isOpen_H).isClosed_compl.union
    (isOpen_near J.e _).isClosed_compl).union (isClosed_trace k.2)).union (isClosed_iUnion_of_finite fun t => ?_)
  unfold shoreOf
  split_ifs
  · exact isClosed_closure
  · exact (N11_4Rdg.shiftH J).isClosedMap _ (isClosed_trace _)

/-- An arrival arc lies in the hull. -/
theorem outer_hull (hJ : Fit J) {c : Curve} (h : (J.box .redraw).F.outer.follows c) (hc : c.trace ⊆ closure half) :
    c.trace ⊆ hullA J := by
  intro p hp
  have h' : (J.A.mid J.i).broad.follows c := by
    have := hJ.box.outer
    rw [← this]; exact h
  obtain ⟨i, hi, hpi⟩ := follows_trace h' hp
  exact Or.inl (subset_closure (mem_iUnion₂.2 ⟨i, hi, hpi, hc hp⟩))

theorem ChartA.cl (C : ChartA J Z r k U a b ℓ m) {u : Sph} (hu : u ∈ closure half) : a.f u ∈ closure half :=
  closure_mono (show a.f '' half ⊆ half from C.good.2.2) (C.good.2.1.2.image_closure (mem_image_of_mem _ hu))

theorem ChartA.clU (C : ChartA J Z r k U a b ℓ m) {u : Sph} (hu : u ∈ closure half) : a.f u ∈ closure U := by
  have h := C.good.2.1.2.image_closure (mem_image_of_mem a.f hu)
  rwa [show a.f '' half = U from C.region] at h

/-- The end is over the pole only. -/
theorem ChartA.end_once (hk : SlitA J k) (C : ChartA J Z r k U a b ℓ m) {u : Sph} (hu : u ∈ closure half)
    (h : a.f u = J.e.turn (pt 0)) : u = pole := by
  have h0 : a.f pole = J.e.turn (pt 0) := C.goal
  refine C.inj pole pole_mem_closure_half u hu (h0 ▸ point_near J _) (h0 ▸ fun h' => ?_) (h.trans h0.symm)
  exact disjoint_left.1 hk.low h' (subset_closure (point_near J _))

theorem half_arrCut (x : ArrChord) {p : Sph} (h : p ∉ half) : p ∈ arrCut J .redraw x := by
  obtain ⟨q, rfl⟩ := (arrShift J .redraw x).surjective p
  exact mem_image_of_mem _ (Or.inl fun hq => h ((dilationHomeo_mem_half (Real.exp_pos _) q).2 hq))

theorem flk_arrCut (x : ArrChord) (t : Side) : flk J (dep x) t ⊆ arrCut J .redraw x := by
  rintro _ ⟨q, hq, rfl⟩
  exact mem_image_of_mem (arrShift J .redraw x) (Or.inr (Or.inl (mem_iUnion.2 ⟨t, hq⟩)))

/-- The near part of a flank lies on the line or on the flank of the chord. -/
theorem shore_arrCut {P : Set Sph} {x : ArrChord} (F : FlanksA J P Z x) (t : Side) :
    shoreOf J (x.key J .redraw) t ⊆ arrCut J .redraw x := by
  intro p hp
  unfold shoreOf at hp
  split_ifs at hp with h
  · exact half_arrCut x (physicalRay_compl_half t hp)
  · exact flk_arrCut x t ((F.facts.sub t h).1 hp)

theorem FlanksA.apart {P : Set Sph} {x : ArrChord} (F : FlanksA J P Z x) : ApartA J (x.key J .redraw) := fun t h =>
  (F.slit t h).mono_left (inter_subset_inter_left _ (F.facts.sub t h).1)

/-- **The arrival from its parts, for one junction.** -/
theorem designOnW_of_steps (B3 : SlitStepG) (B4 : TopStepG) (B5 : ChartStepG) (B6 : MeasStepG) (B7 : GateStepG) (B8 : CutStepG)
    (B9 : SideStepG) (B10 : CoverStepG) (hJ : Fit J) (hA : Arcs J) (hU : ∃ c, Uses (J.A.mid J.i) J.e c) {P : Set Sph}
    (hP : SeatA J P Z) (hr : ∀ s, -2 < r s) (N₀ : ℕ) (B₀ : ℝ) :
    DesignOnW J .redraw r fun x => ChdA J x r N₀ B₀ ∧ FlanksA J P Z x := by
  classical
  obtain ⟨alt, hm, halt⟩ := B6 J hJ Z r
  obtain ⟨δ, H, hδ, hH, hG⟩ := B7 J hJ hA P Z hP r
  let Pr : Key → SphereMap × (Fin 2 → Gate) → Prop := fun k p => ∃ (U : Set Sph) (b ℓ m : Side → ℝ), DomA J k U ∧
    ChartA J Z r k U (alt k) b ℓ m ∧
    (∀ N B, (alt k).bounded N B → Partition.validW ⟨alt k, p.1, p.2⟩ N B δ) ∧ PlacedA J Z ℓ m ⟨alt k, p.1, p.2⟩ ∧
    ∀ i, |level ((alt k).f (p.2 i rCenter))| ≤ H
  let G : Key → SphereMap × (Fin 2 → Gate) := fun k => if h : ∃ p, Pr k p then h.choose else default
  have hPr : ∀ x : ArrChord, ChdA J x r N₀ B₀ → FlanksA J P Z x → Pr (x.key J .redraw) (G (x.key J .redraw)) := by
    intro x ok F
    obtain ⟨hk, hR⟩ := B3 J hJ hA r N₀ B₀ x ok
    obtain ⟨U, hd, -⟩ := B4 J hJ hA hU P Z hP r N₀ B₀ x ok F hk hR
    obtain ⟨a, b, ℓ, m, C⟩ := B5 J hJ hA P Z hP r hr N₀ B₀ x ok F hk hR U hd
    obtain ⟨b', ℓ', m', C'⟩ := halt _ U a b ℓ m hk hd C
    obtain ⟨core, gate, h1, h2, h3⟩ := hG _ U _ b' ℓ' m' hk F.apart hd C'
    have h : ∃ p, Pr (x.key J .redraw) p := ⟨(core, gate), U, b', ℓ', m', hd, C', h1, h2, h3⟩
    show Pr _ (if h : ∃ p, Pr (x.key J .redraw) p then h.choose else default)
    rw [dite_eq_left h]
    exact h.choose_spec
  refine ⟨1, |r .left| + |r .right| + 1, δ, H, by positivity, hδ, hH, alt, fun k => (G k).1, fun k => (G k).2, hm,
    fun x ⟨ok, F⟩ => ?_⟩
  obtain ⟨U, b, ℓ, m, hd, C, hv, hp, hl⟩ := hPr x ok F
  obtain ⟨hk, hR⟩ := B3 J hJ hA r N₀ B₀ x ok
  -- the flanks meet only at the end; the domain of the key is unique
  have hUU : ∀ U', DomA J (x.key J .redraw) U' → U' = U := by
    intro U' hd'
    obtain ⟨z, -, e⟩ := hd.comp
    obtain ⟨z', -, e'⟩ := hd'.comp
    set p := (J.box .free).F.box.F (((-1 / 2 : ℝ)) : ℂ) with hpd
    have hmem : p ∈ (J.box .free).F.box.F '' {z : ℂ | z.re ∈ Ioo (-1) 0 ∧ |z.im| < 2} :=
      mem_image_of_mem _ (by
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [ofReal_re]; norm_num
        · rw [ofReal_re]; norm_num
        · rw [ofReal_im]; norm_num)
    have h1 := hd.inner hmem
    have h2 := hd'.inner hmem
    rw [e] at h1
    rw [e'] at h2
    rw [e, e', connectedComponentIn_eq h1, connectedComponentIn_eq h2]
  obtain ⟨U', hd', hap⟩ := B4 J hJ hA hU P Z hP r N₀ B₀ x ok F hk hR
  obtain rfl := hUU U' hd'
  set k := x.key J .redraw with hkd
  set Q : Partition 2 := altPart alt (fun k => (G k).1) (fun k => (G k).2) k with hQ
  have hL := hJ.pos
  have hv0 : Partition.validW Q 1 (|r .left| + |r .right| + 1) δ := hv _ _ C.bounded
  have hv1 : ∃ N B δ, 0 < δ ∧ Partition.validW Q N B δ := ⟨_, _, _, hδ, hv0⟩
  have hcut := B8 J hJ hA P Z hP r N₀ B₀ x ok F hk hR U' Q b ℓ m hd C hv1 hp
  obtain ⟨hmeet, hback⟩ := B9 J hJ hA P Z hP r N₀ B₀ x ok F hk hR U' Q b ℓ m hd C hv1 hp hcut
  have hcl : ∀ q ∈ fitDom Q, q ∈ closure half := fitDom_subset_closure hv0
  have hpole : Q.d.f pole = J.e.turn (pt 0) := C.goal
  obtain ⟨h, -, -, hU3, h6, -⟩ := hR.rest
  have hslit : k.2.trace ⊆ arrPath J .redraw x := hU3 ▸ subset_union_left
  have hpath : arrPath J .redraw x ⊆ arrCut J .redraw x := image_mono fun _ h => Or.inr (Or.inr h)
  have h0c : Q.d.f (pt 0) = k.2.start := C.launch
  -- the two parts of the line in the fit domain
  have hout : ∀ (s : Side) (y : ℝ), y ∈ s.ray → m s < |y| → Q.d.f (realPt y) ∈ shoreOf J k (arriveSide J.e s) ∧
      Q.d.f (realPt y) ∉ k.2.trace ∧ Q.d.f (realPt y) ∈ Win J ∧ Q.d.f (realPt y) ∈ J.e.near (-(5 * J.L)) := by
    intro s y hy h
    have h1 := C.outer s |y| ((C.order s).2.2.trans_lt h)
    have h2 := C.low s |y| h
    rw [← ray_abs hy] at h1 h2
    exact ⟨h1.1, h1.2.1, h1.2.2, h2⟩
  have hin : ∀ (s : Side) (y : ℝ), y ∈ s.ray → |y| < ℓ s → Q.d.f (realPt y) ∈ k.2.trace ∧ Q.d.f (realPt y) ∈ Win J := by
    intro s y hy h
    obtain ⟨t, ht, e, h2, -⟩ := C.bank s |y| ⟨abs_nonneg y, h⟩
    rw [← ray_abs hy] at e
    have e' : Q.d.f (realPt y) = k.2.run t := e
    rw [e']
    exact ⟨mem_image_of_mem _ (Ico_subset_Icc_self ht), h2 t ⟨ht.1, le_rfl⟩⟩
  -- where the core meets the cut of the key, there is the cut of the chord
  have hsame : ∀ q ∈ fitDom Q, Q.d.f q ∈ gcut J k → Q.d.f q ∈ arrCut J .redraw x := by
    intro q hq hK
    have hqh : q ∉ half := fun hh => by
      have h1 : Q.d.f q ∈ U' := by
        rw [← show Q.d.f '' half = U' from C.region]; exact mem_image_of_mem _ hh
      obtain ⟨z, -, e⟩ := hd.comp
      exact (connectedComponentIn_subset (gcut J k)ᶜ z (e ▸ h1) : Q.d.f q ∈ (gcut J k)ᶜ) hK
    rcases boundary_cases (hcl q hq) hqh with rfl | rfl | ⟨s, y, hy, rfl⟩
    · rw [h0c]; exact hpath (hslit (mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩))
    · rw [hpole]; exact half_arrCut x (turn_line J.e)
    · rcases hp.rail s y hy hq with h | ⟨h, -⟩
      · exact shore_arrCut F _ (hout s y hy h).1
      · exact hpath (hslit (hin s y hy h).1)
  have hhK : halfᶜ ⊆ gcut J k := fun p hp => Or.inl (Or.inl (Or.inl hp))
  have hcomp : IsComp (gcut J k)ᶜ Q.d.region := by
    rw [show Q.d.region = U' from C.region]; exact hd.comp
  have hpK : Q.d.f pole ∈ gcut J k := by rw [hpole]; exact hhK (turn_line J.e)
  have hback' : ∀ q ∈ fitDom Q, ∀ p ∈ closure half, (x.zoomed J .redraw).f p = Q.d.f q →
      ∀ᶠ z in 𝓝[half] p, (x.zoomed J .redraw).f z ∈ Q.d.region := by
    rw [show Q.d.region = U' from C.region]; exact hback
  have hreg : SlitRegions (x.zoomed J .redraw) Q :=
    slitRegions_of_comp hv0 C.good (isClosed_gcut J k) ((arrShift J .redraw x).isClosedMap _ (isClosed_arrBase x)) hhK hcomp
      (chd_isComp ok) hpK hmeet hcut hsame hback' (chd_localAt_launch ok)
  exact
    { valid := hv0
      goal := C.goal.trans (fit_point hJ).symm
      once := fun u hu h => C.end_once hk hu (h.trans (fit_point hJ))
      legal := C.legal hr
      one := C.one
      total := fun s => ⟨C.read_zero (C.pos s), by rw [word_total_eq, show Q.d.w.atSide s = _ from C.word s]; simp⟩
      room := fun h => absurd h (by simp)
      level := hl
      launch := C.launch.trans hR.tip
      cut := ⟨gcut J k, isClosed_gcut J k, hhK, hcomp, hpK, hmeet, hcut, hsame⟩
      back := hback'
      line := fun s y hy hq => by
        have hwin : Win J ⊆ J.e.near (-(20 * J.L)) := near_sub J.e (by linarith)
        rcases hp.rail s y hy hq with h | ⟨h, h'⟩
        · obtain ⟨g1, g2, g3, g4⟩ := hout s y hy h
          have hne : Q.d.f (realPt y) ≠ J.e.turn (pt 0) := fun e =>
            OnePoint.coe_ne_infty _ (C.end_once hk (hcl _ hq) e)
          have hnp : Q.d.f (realPt y) ∉ arrPath J .redraw x := by
            rw [← hU3]
            rintro (h1 | ⟨u, hu, e⟩)
            · exact g2 h1
            · exact h6 u hu (e ▸ near_sub J.e (by linarith) g4)
          refine ⟨hwin g3, Or.inl ⟨hnp, ?_, fun e => g2 ?_, fun e => hne (e.trans ok.goal), C.read ((C.order s).2.2.trans h.le)⟩⟩
          · rintro ⟨p, hp' | hp', e⟩
            · refine hne (hap (arriveSide J.e s) _ (C.clU (hcl _ hq)) g4 g2 g1 ?_)
              rw [← arrive_opp]
              exact ⟨p, hp', e⟩
            · exact hnp ⟨p, hp', e⟩
          · rw [e, ← hR.tip]; exact mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩
        · exact ⟨hwin (hin s y hy h).2, Or.inr ⟨h', C.read_zero (h.trans_le (C.order s).2.1)⟩⟩
      zero := hp.zero
      pole := hp.pole
      shield := fun c _ h0 hc hu => by
        have h1 : ContinuousOn Q.d.f c.trace := C.good.2.1.2.mono hc
        have h2 : (c.map Q.d.f).trace = Q.d.f '' c.trace := N53_2Fin.trace_map_on h1
        have h3 : (c.map Q.d.f).trace ⊆ closure half := by
          rw [h2]; rintro _ ⟨u, hu, rfl⟩; exact C.cl (hc hu)
        refine hp.holds c.trace (isPreconnected_Icc.image _ (N11_3Fin.run_cont c)) hc
          (h0 ▸ mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩) ?_
        show Q.d.f '' c.trace ⊆ _
        rw [← h2]
        exact outer_hull hJ hu.2 h3
      cover := B10 J hJ hA P Z hP r N₀ B₀ x ok F hk hR U' Q b ℓ m hd C hv1 hp hreg }

theorem DesignOnW.mono {κ : Shape} {X Y : ArrChord → Prop} (h : DesignOnW J κ r Y) (hXY : ∀ x, X x → Y x) :
    DesignOnW J κ r X := by
  obtain ⟨N, B, δ, H, hB, hδ, hH, alt, core, gate, hm, hx⟩ := h
  exact ⟨N, B, δ, H, hB, hδ, hH, alt, core, gate, hm, fun x h => hx x (hXY x h)⟩

/-- **The arrival at `redraw` from its parts.** -/
theorem designAtW_redraw_of_steps (B1 : SeatStepR) (B3 : SlitStepG) (B4 : TopStepG) (B5 : ChartStepG) (B6 : MeasStepG) (B7 : GateStepG)
    (B8 : CutStepG) (B9 : SideStepG) (B10 : CoverStepG) : DesignAtW .redraw := by
  intro J hJ _ hU r hr N₀ B₀
  obtain ⟨P, Z, hP, hF⟩ := B1 J hJ hU
  exact (designOnW_of_steps B3 B4 B5 B6 B7 B8 B9 B10 (fit_of_ok hJ) (arcs_of_ok hJ) hU hP hr N₀ B₀).mono fun x ok =>
    ⟨chdA_of_ok ok, hF r N₀ B₀ x ok⟩

/-- **The arrival at `walk s` from its parts.** -/
theorem designAtW_walk_of_steps (B2 : SeatStepW) (B3 : SlitStepG) (B4 : TopStepG) (B5 : ChartStepG) (B6 : MeasStepG) (B7 : GateStepG)
    (B8 : CutStepG) (B9 : SideStepG) (B10 : CoverStepG) (s : Side) : DesignAtW (.walk s) := by
  intro J hJ hs hU r hr N₀ B₀
  obtain ⟨P, Z, hP, hF⟩ := B2 J hJ s hs hU
  refine designOn_walk ((designOnW_of_steps B3 B4 B5 B6 B7 B8 B9 B10 (twin_fit hJ hs) (twin_arcs hJ hs) hU hP hr N₀ B₀).mono ?_)
  rintro _ ⟨y, ok, rfl⟩
  exact ⟨twin_chdA ok, hF r N₀ B₀ y ok⟩

/-- **The arrival comparison at all shapes**, from the shape `free` and the parts. -/
theorem arrivalLocal_of_steps (h : DesignAt .free) (B1 : SeatStepR) (B2 : SeatStepW) (B3 : SlitStepG) (B4 : TopStepG)
    (B5 : ChartStepG) (B6 : MeasStepG) (B7 : GateStepG) (B8 : CutStepG) (B9 : SideStepG) (B10 : CoverStepG) : ArrivalLocalStmt :=
  arrivalLocal_of_designsW fun κ => match κ with
    | .free => designAtW_of_designAt h
    | .redraw => designAtW_redraw_of_steps B1 B3 B4 B5 B6 B7 B8 B9 B10
    | .walk s => designAtW_walk_of_steps B2 B3 B4 B5 B6 B7 B8 B9 B10 s

end Lib.N11_4Arw
end IGBlueprint
