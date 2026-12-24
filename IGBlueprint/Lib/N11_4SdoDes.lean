import IGBlueprint.Lib.N11_4SdoFit
import IGBlueprint.Lib.N11_4SdaWka

/-! # Node 11.4, the arrival of a walk: the comparison for the chords `OKV`

`arrivalAtV_walk : ArrivalAtV (.walk s)`. The proof is that of `N11_4SdaWka`; new is the second case of `LineV`: with a point the fit domain holds the line a little beyond it. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Sdo

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Arv
  IGBlueprint.Lib.N11_4Arw IGBlueprint.Lib.N11_4Awt IGBlueprint.Lib.N11_4Arb
open IGBlueprint.Lib.N11_4Rdg (bar flk shoreOf)
open IGBlueprint.Lib.N11_4Wlk (Fit twin twin_fit fit_of_ok)

variable {J : Junction} {Z P S : Set Sph} {r r' : Side → ℝ} {k : Key} {U : Set Sph} {a : ChordData} {b ℓ m : Side → ℝ}

/-- **The arrival from its parts, for one junction.** -/
theorem designOnV_of_seated (hJ : Fit J) (hA : Arcs J)
    (hU : ∃ c, Uses (J.A.mid J.i) J.e c) {V : Set Sph} (hP : SeatA J P Z) (hV : IsClosed V) (hVZ : Disjoint V Z)
    (hr : ∀ s, -2 < r s) (N₀ : ℕ) (B₀ : ℝ) : DesignOnV J .redraw r fun x => SeatedB J P Z V 0 N₀ B₀ (bare x) := by
  classical
  have B4 := topStepB
  have B5 := N11_4Awc.chartStepC
  have B7 := N11_4Awg.gateStepC
  obtain ⟨S, hS, B4⟩ := B4 J hJ hA hU P Z V hP hV hVZ
  obtain ⟨alt, hm, halt⟩ := measStepB J hJ Z S r
  obtain ⟨δ, H, hδ, hH, hG⟩ := B7 J hJ hA P Z S hP hS r
  let Pr : Key → SphereMap × (Fin 2 → Gate) → Prop := fun k p => ∃ (U : Set Sph) (b ℓ m : Side → ℝ), DomB J S k U ∧
    ChartB J Z r k U (alt k) b ℓ m ∧
    (∀ N B, (alt k).bounded N B → Partition.validW ⟨alt k, p.1, p.2⟩ N B δ) ∧ PlacedB J Z S ℓ m ⟨alt k, p.1, p.2⟩ ∧
    ∀ i, |level ((alt k).f (p.2 i rCenter))| ≤ H
  let G : Key → SphereMap × (Fin 2 → Gate) := fun k => if h : ∃ p, Pr k p then h.choose else default
  have hPr : ∀ x : ArrChord, SeatedB J P Z V 0 N₀ B₀ (bare x) → Pr (x.key J .redraw) (G (x.key J .redraw)) := by
    intro x X
    obtain ⟨hk, hR⟩ := slitStepG J hJ hA 0 N₀ B₀ (bare x) X.ok
    obtain ⟨⟨U, hd⟩, -⟩ := B4 0 N₀ B₀ (bare x) X.ok X.flanks X.early hk hR
    obtain ⟨a, b, ℓ, m, C⟩ := B5 J hJ hA P Z S hP hS 0 (fun _ => by norm_num) N₀ B₀ (bare x) X.ok X.flanks hk hR X.slit X.split U hd
    obtain ⟨b', ℓ', m', C'⟩ := halt _ U _ b ℓ m hk hd (C.reweigh r)
    obtain ⟨core, gate, h1, h2, h3⟩ := hG _ U _ b' ℓ' m' hk X.flanks.apart (N11_4Awg.keyP_of_flanks X.flanks) hd C'
    have h : ∃ p, Pr (x.key J .redraw) p := ⟨(core, gate), U, b', ℓ', m', hd, C', h1, h2, h3⟩
    show Pr _ (if h : ∃ p, Pr (x.key J .redraw) p then h.choose else default)
    rw [dite_eq_left h]
    exact h.choose_spec
  refine ⟨1, |r .left| + |r .right| + 1, δ, H, by positivity, hδ, hH, alt, fun k => (G k).1, fun k => (G k).2, hm,
    fun x X => ?_⟩
  obtain ⟨ok, F, FE, FS, -⟩ := id X
  obtain ⟨U, b, ℓ, m, hd, C, hv, hp, hl⟩ := hPr x X
  obtain ⟨hk, hR⟩ := slitStepG J hJ hA 0 N₀ B₀ (bare x) ok
  obtain ⟨-, hap⟩ := B4 0 N₀ B₀ (bare x) ok F FE hk hR
  set k := x.key J .redraw with hkd
  set Q : Partition 2 := altPart alt (fun k => (G k).1) (fun k => (G k).2) k with hQ
  have hL := hJ.pos
  have hv0 : Partition.validW Q 1 (|r .left| + |r .right| + 1) δ := hv _ _ C.bounded
  have hv1 : ∃ N B δ, 0 < δ ∧ Partition.validW Q N B δ := ⟨_, _, _, hδ, hv0⟩
  -- the same partition with the weights `0`, for the parts about the chord
  set Q₀ : Partition 2 := ⟨⟨N11_4Avc.wd 0 b, Q.d.f⟩, Q.core, Q.gate⟩ with hQ₀
  have C₀ : ChartB J Z 0 k U Q₀.d b ℓ m := C.reweigh 0
  have hv2 : ∃ N B δ, 0 < δ ∧ Partition.validW Q₀ N B δ := ⟨_, _, _, hδ, validW_reweigh hv0 (by rw [show Q.d.w = _ from C.word_wd]; exact marks_wd _ _ _) C₀.good C₀.bounded⟩
  have hp₀ : PlacedB J Z S ℓ m Q₀ := ⟨hp.holds, hp.keeps, hp.rail, hp.zero, hp.pole⟩
  have hcut : ∀ q ∈ fitDom Q, Q.d.f q ∉ closure (arrCut J .redraw x \ gcut J (x.key J .redraw)) :=
    cutStepC J hJ hA P Z S hP hS 0 N₀ B₀ (bare x) ok F FS hk hR U Q₀ b ℓ m hd C₀ hv2 hp₀
  obtain ⟨hmeet, hback⟩ : (∃ q ∈ fitDom Q, Q.d.f q ∈ (x.zoomed J .redraw).region) ∧
      ∀ q ∈ fitDom Q, ∀ p ∈ closure half, (x.zoomed J .redraw).f p = Q.d.f q → ∀ᶠ z in 𝓝[half] p, (x.zoomed J .redraw).f z ∈ U :=
    sideStepB J hJ hA P Z S hP hS 0 N₀ B₀ (bare x) ok F hk hR U Q₀ b ℓ m hd C₀ hv2 hp₀ hcut
  have hcl : ∀ q ∈ fitDom Q, q ∈ closure half := fitDom_subset_closure hv0
  have hpole : Q.d.f pole = J.e.turn (pt 0) := C.goal
  obtain ⟨h, -, -, hU3, h6, -⟩ := hR.rest
  have hslit : k.2.trace ⊆ arrPath J .redraw x := hU3 ▸ subset_union_left
  have hpath : arrPath J .redraw x ⊆ arrCut J .redraw x := image_mono fun _ h => Or.inr (Or.inr h)
  have h0c : Q.d.f (pt 0) = k.2.start := C.launch
  -- the two parts of the line in the fit domain
  have hout : ∀ (s : Side) (y : ℝ), y ∈ s.ray → m s < |y| → Q.d.f (realPt y) ∈ shoreOf J k (arriveSide J.e s) ∧
      Q.d.f (realPt y) ∉ k.2.trace ∧ Q.d.f (realPt y) ∈ Win J ∧ Q.d.f (realPt y) ∈ J.e.near (-(6 * J.L)) := by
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
      have h1 : Q.d.f q ∈ U := by
        rw [← show Q.d.f '' half = U from C.region]; exact mem_image_of_mem _ hh
      obtain ⟨z, -, e⟩ := hd.comp
      exact (connectedComponentIn_subset (gcut J k)ᶜ z (e ▸ h1) : Q.d.f q ∈ (gcut J k)ᶜ) hK
    rcases boundary_cases (hcl q hq) hqh with rfl | rfl | ⟨s, y, hy, rfl⟩
    · rw [h0c]; exact hpath (hslit (mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩))
    · rw [hpole]; exact half_arrCut x (turn_line J.e)
    · rcases hp.rail s y hy hq with h | ⟨h, -⟩
      · exact shore_arrCut (x := bare x) F _ (hout s y hy h).1
      · exact hpath (hslit (hin s y hy h).1)
  have hhK : halfᶜ ⊆ gcut J k := fun p hp => Or.inl (Or.inl (Or.inl hp))
  have hcomp : IsComp (gcut J k)ᶜ Q.d.region := by
    rw [show Q.d.region = U from C.region]; exact hd.comp
  have hpK : Q.d.f pole ∈ gcut J k := by rw [hpole]; exact hhK (turn_line J.e)
  have hback' : ∀ q ∈ fitDom Q, ∀ p ∈ closure half, (x.zoomed J .redraw).f p = Q.d.f q →
      ∀ᶠ z in 𝓝[half] p, (x.zoomed J .redraw).f z ∈ Q.d.region := by
    rw [show Q.d.region = U from C.region]; exact hback
  have hreg : SlitRegions (x.zoomed J .redraw) Q :=
    slitRegions_of_comp hv0 C.good (isClosed_gcut J k) ((arrShift J .redraw x).isClosedMap _ (isClosed_arrBase x)) hhK hcomp
      (chd_isComp (x := bare x) ok) hpK hmeet hcut hsame hback' (chd_localAt_launch (x := bare x) ok)
  have hreg₀ : SlitRegions ((bare x).zoomed J .redraw) Q₀ := ⟨hreg.near, hreg.back, hreg.outside, hreg.launch⟩
  refine ⟨?_, fun s y hy hq => ?_⟩
  swap
  · have hwin : Win J ⊆ Wn J := near_sub J.e (by linarith)
    rcases hp.rail s y hy hq with h | ⟨h, hseg⟩
    · obtain ⟨g1, g2, g3, g4⟩ := hout s y hy h
      have hne : Q.d.f (realPt y) ≠ J.e.turn (pt 0) := fun e => OnePoint.coe_ne_infty _ (C.end_once hk (hcl _ hq) e)
      have hnp : Q.d.f (realPt y) ∉ arrPath J .redraw x := by
        rw [show arrPath J .redraw x = _ from hU3.symm]
        rintro (h1 | ⟨u, hu, e⟩)
        · exact g2 h1
        · exact h6 u hu (e ▸ g4)
      refine ⟨hwin g3, Or.inl ⟨hnp, ?_, fun e => g2 ?_, fun e => hne (e.trans ok.goal), C.read ((C.order s).2.2.trans h.le)⟩⟩
      · obtain ⟨T, t1, t2, t3, t4, t5, t6⟩ := C.tail hk s h
        rw [← ray_abs hy] at t6
        exact hap s T t1 t2 t3 t4 t5 _ t6 hne
      · rw [e, show (x.zoomed J .redraw).launch = _ from hR.tip.symm]; exact mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩
    · refine ⟨hwin (hin s y hy h).2, Or.inr ⟨C.read_zero (h.trans_le (C.order s).2.1), ?_⟩⟩
      obtain ⟨ε, hε, hop⟩ := Metric.eventually_nhds_iff.1 (line_open hv0 hq)
      have hy0 := (ray_eq hy).2
      set ρ := |y| + min (ε / 2) ((ℓ s - |y|) / 2) with hρ
      have hm : 0 < min (ε / 2) ((ℓ s - |y|) / 2) := lt_min (by linarith) (by linarith)
      have hρ1 : ρ < ℓ s := by have := min_le_right (ε / 2) ((ℓ s - |y|) / 2); linarith
      have hρ2 : ρ < |y| + ε := by have := min_le_left (ε / 2) ((ℓ s - |y|) / 2); linarith
      have hρ0 : 0 < ρ := by linarith
      refine ⟨s.sign * ρ, (ray_sign hρ0).1, by rw [(ray_sign hρ0).2]; linarith, fun t ht => ?_⟩
      have ht1 : |t| ≤ ρ := (abs_uIcc ht).trans (ray_sign hρ0).2.le
      have hts : t = s.sign * |t| := by
        rcases mem_uIcc.1 ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases s <;> simp only [Side.sign] at h1 h2 ⊢
        · have : t = 0 := by linarith
          simp [this]
        · rw [abs_of_nonneg h1, one_mul]
        · rw [abs_of_nonpos h2]; ring
        · have : t = 0 := by linarith
          simp [this]
      obtain ⟨τ, hτ, e, h2, -⟩ := C.bank s |t| ⟨abs_nonneg t, ht1.trans_lt hρ1⟩
      rw [← hts] at e
      have e' : Q.d.f (realPt t) = k.2.run τ := e
      refine ⟨?_, ?_, ?_⟩
      · by_cases hle : |t| ≤ |y|
        · refine hseg t ?_
          rw [hts]; exact uIcc_ray hy (abs_nonneg _) hle
        · refine hop ?_
          rw [hts, (ray_eq hy).1, Real.dist_eq, ← mul_sub, abs_mul, show |s.sign| = 1 by cases s <;> simp [Side.sign], one_mul]
          rw [abs_of_pos (by linarith [not_le.1 hle])]; linarith
      · rw [e']; exact hwin (h2 τ ⟨hτ.1, le_rfl⟩)
      · rw [e']; exact hslit (mem_image_of_mem _ (Ico_subset_Icc_self hτ))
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
            rw [show arrPath J .redraw x = _ from hU3.symm]
            rintro (h1 | ⟨u, hu, e⟩)
            · exact g2 h1
            · exact h6 u hu (e ▸ g4)
          refine ⟨hwin g3, Or.inl ⟨hnp, ?_, fun e => g2 ?_, fun e => hne (e.trans ok.goal), C.read ((C.order s).2.2.trans h.le)⟩⟩
          · obtain ⟨T, t1, t2, t3, t4, t5, t6⟩ := C.tail hk s h
            rw [← ray_abs hy] at t6
            exact hap s T t1 t2 t3 t4 t5 _ t6 hne
          · rw [e, show (x.zoomed J .redraw).launch = _ from hR.tip.symm]; exact mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩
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
        exact (outer_hull hJ hu.2 h3).trans hS.base
      cover := coverStepB J hJ hA P Z S hP hS 0 N₀ B₀ (bare x) ok F hk hR U Q₀ b ℓ m hd C₀ hv2 hp₀ hreg₀ }

theorem DesignOnV.mono {κ : Shape} {X Y : ArrChord → Prop} (h : DesignOnV J κ r Y) (hXY : ∀ x, X x → Y x) : DesignOnV J κ r X := by
  obtain ⟨N, B, δ, H, hB, hδ, hH, alt, core, gate, hm, hx⟩ := h
  exact ⟨N, B, δ, H, hB, hδ, hH, alt, core, gate, hm, fun x h => hx x (hXY x h)⟩

theorem designAtV_walk (s : Side) : DesignAtV (.walk s) := by
  intro J hJ hs hU r hr N₀ B₀
  obtain ⟨P, Z, V, hP, hV, hVZ, hF⟩ := N11_4Awa.seatW_split hJ hs hU
  refine designOnV_walk ((designOnV_of_seated (twin_fit hJ hs) (twin_arcs hJ hs) hU hP hV hVZ hr N₀ B₀).mono ?_)
  rintro _ ⟨y, ⟨ok, hh⟩, rfl⟩
  obtain ⟨h1, h2, h3⟩ := hF 0 N₀ B₀ (bare y) ok
  have h0 : ChdA (twin J s) (bare (twinArr J y)) 0 N₀ B₀ := twin_chdA ok
  exact ⟨h0, h1, h2, h3, slitIn_of_path (slitStepG _ (twin_fit hJ hs) (twin_arcs hJ hs) 0 N₀ B₀ _ h0).2 hh⟩

/-- **The arrival comparison of a walk, for the chords `OKV`.** -/
theorem arrivalAtV_walk (s : Side) : ArrivalAtV (.walk s) := arrivalAtV_of_design (designAtV_walk s)

end Lib.N11_4Sdo
end IGBlueprint
