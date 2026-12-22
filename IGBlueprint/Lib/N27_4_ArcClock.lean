import IGBlueprint.S27OrderData
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N5_2P
import IGBlueprint.Lib.N74_1Full
import IGBlueprint.Lib.N27_4_ArcRead
import IGBlueprint.Lib.N27_4CaptureAgree
import IGBlueprint.Lib.N27_4SlitTransfer

/-!
# Node 27.4: the clock of an initial part of a simple curve

A simple curve which traces an initial part of a simple arc runs on a strictly increasing clock of
that arc. Hence the visible part of a gate line is an initial part of its passage.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib

/-- `d` runs through `X` on `[0, T]` with the strictly increasing clock `φ`, whose inverse is `ψ`. -/
structure ArcClock (X : ℝ → Sph) (d : Curve) (φ ψ : ℝ → ℝ) (T : ℝ) : Prop where
  hT : T ∈ Ioc (0 : ℝ) 1
  zero : φ 0 = 0
  one : φ 1 = T
  cont : ContinuousOn φ (Icc 0 1)
  mono : StrictMonoOn φ (Icc 0 1)
  cont' : ContinuousOn ψ (Icc 0 T)
  mono' : StrictMonoOn ψ (Icc 0 T)
  left : ∀ t ∈ Icc (0 : ℝ) 1, ψ (φ t) = t
  right : ∀ u ∈ Icc 0 T, φ (ψ u) = u
  maps : ∀ t ∈ Icc (0 : ℝ) 1, φ t ∈ Icc 0 T
  maps' : ∀ u ∈ Icc 0 T, ψ u ∈ Icc (0 : ℝ) 1
  run : ∀ t ∈ Icc (0 : ℝ) 1, d.run t = X (φ t)

theorem continuousOn_arc_clock {X : ℝ → Sph} (hX : ContinuousOn X (Icc 0 1))
    (hi : InjOn X (Icc 0 1)) {τ : ℝ → ℝ} {D : Set ℝ} (hm : MapsTo τ D (Icc 0 1))
    {Y : ℝ → Sph} (hY : ContinuousOn Y D) (h : ∀ u ∈ D, Y u = X (τ u)) : ContinuousOn τ D := by
  let g : Icc (0 : ℝ) 1 → Sph := fun t => X t
  have hgc : Continuous g := hX.comp_continuous continuous_subtype_val fun t => t.2
  have hg : Topology.IsClosedEmbedding g :=
    hgc.isClosedEmbedding fun t t' ht => Subtype.ext (hi t.2 t'.2 ht)
  rw [continuousOn_iff_continuous_domRestrict] at hY ⊢
  let σ : D → Icc (0 : ℝ) 1 := fun u => ⟨τ u, hm u.2⟩
  have hσ : Continuous σ := hg.isInducing.continuous_iff.2 (hY.congr fun u => h u u.2)
  exact continuous_subtype_val.comp hσ

theorem exists_arcClock {X : ℝ → Sph} (hX : ContinuousOn X (Icc 0 1)) (hXi : InjOn X (Icc 0 1))
    {d : Curve} (hd : d.Simple) {T : ℝ} (hT : T ∈ Ioc (0 : ℝ) 1) (h0 : d.run 0 = X 0)
    (htr : d.trace = X '' Icc 0 T) : ∃ φ ψ : ℝ → ℝ, ArcClock X d φ ψ T := by
  have hT1 : Icc (0 : ℝ) T ⊆ Icc 0 1 := Icc_subset_Icc_right hT.2
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, ∃ u ∈ Icc (0 : ℝ) T, X u = d.run t := fun t ht => by
    have h : d.run t ∈ d.trace := ⟨t, ht, rfl⟩
    rw [htr] at h
    exact h
  have h2 : ∀ u ∈ Icc (0 : ℝ) T, ∃ t ∈ Icc (0 : ℝ) 1, d.run t = X u := fun u hu => by
    have h : X u ∈ d.trace := by
      rw [htr]
      exact ⟨u, hu, rfl⟩
    exact h
  choose! φ hφ hφX using h1
  choose! ψ hψ hψd using h2
  have hψφ : ∀ t ∈ Icc (0 : ℝ) 1, ψ (φ t) = t := fun t ht =>
    hd (hψ _ (hφ t ht)) ht ((hψd _ (hφ t ht)).trans (hφX t ht))
  have hφψ : ∀ u ∈ Icc (0 : ℝ) T, φ (ψ u) = u := fun u hu =>
    hXi (hT1 (hφ _ (hψ u hu))) (hT1 hu) ((hφX _ (hψ u hu)).trans (hψd u hu))
  have hφ0 : φ 0 = 0 := hXi (hT1 (hφ 0 h0m)) h0m ((hφX 0 h0m).trans h0)
  have hφc : ContinuousOn φ (Icc 0 1) :=
    continuousOn_arc_clock hX hXi (fun t ht => hT1 (hφ t ht))
      (N17_2Window.continuous_run d).continuousOn fun t ht => (hφX t ht).symm
  have hψc : ContinuousOn ψ (Icc 0 T) :=
    continuousOn_clock hd hψ (hX.mono hT1) fun u hu => (hψd u hu).symm
  have hφi : InjOn φ (Icc 0 1) := fun s hs t ht h =>
    (hψφ s hs).symm.trans ((congrArg ψ h).trans (hψφ t ht))
  have hφm : StrictMonoOn φ (Icc 0 1) :=
    hφc.strictMonoOn_of_injOn_Icc zero_le_one (hφ0.le.trans (hφ 1 h1m).1) hφi
  have hψm : StrictMonoOn ψ (Icc 0 T) := fun u hu v hv huv => by
    by_contra hge
    have h3 := hφm.monotoneOn (hψ v hv) (hψ u hu) (not_lt.1 hge)
    rw [hφψ v hv, hφψ u hu] at h3
    exact absurd h3 (not_le.2 huv)
  have hTm : T ∈ Icc (0 : ℝ) T := ⟨hT.1.le, le_rfl⟩
  have hφ1 : φ 1 = T := le_antisymm (hφ 1 h1m).2 (by
    have h3 := hφm.monotoneOn (hψ T hTm) h1m (hψ T hTm).2
    rwa [hφψ T hTm] at h3)
  exact ⟨φ, ψ, hT, hφ0, hφ1, hφc, hφm, hψc, hψm, hψφ, hφψ, hφ, hψ, fun t ht => (hφX t ht).symm⟩

/-- A closed set that is met before time one contains the point at the first hitting time. -/
theorem run_firstTime_mem {c : Curve} {E : Set Sph} (hE : IsClosed E) (h : c.firstTime E < 1) :
    c.run (c.firstTime E) ∈ E := by
  have h1 : IsClosed {t | t ∈ unitInterval ∧ c.run t ∈ E} :=
    isClosed_Icc.inter (hE.preimage (N17_2Window.continuous_run c))
  have h2 : IsClosed (insert 1 {t | t ∈ unitInterval ∧ c.run t ∈ E}) := by
    rw [insert_eq]
    exact isClosed_singleton.union h1
  have h3 : BddBelow (insert (1 : ℝ) {t | t ∈ unitInterval ∧ c.run t ∈ E}) :=
    ⟨0, by
      rintro t (rfl | ht)
      · exact zero_le_one
      · exact ht.1.1⟩
  rcases h2.csInf_mem (insert_nonempty _ _) h3 with h4 | h4
  · exact absurd h4 h.ne
  · exact h4.2

theorem im_value_nonneg {p : Sph} (hp : p ∈ closure half) (hne : p ≠ pole) :
    0 ≤ (value p).im := by
  by_contra hlt
  have hz := N74_1Full.pt_value hne
  have ho : IsOpen (pt '' {z : ℂ | z.im < 0}) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt Complex.continuous_im continuous_const)
  obtain ⟨y, ⟨z, hz1, hzy⟩, ⟨w, hw, hwy⟩⟩ :=
    mem_closure_iff.1 hp _ ho ⟨value p, not_le.1 hlt, hz⟩
  have h : w = z := OnePoint.coe_injective (hwy.trans hzy.symm)
  have h1 : 0 < w.im := hw
  rw [h] at h1
  exact lt_asymm h1 hz1

theorem translate_neg_cancel (a : ℂ) (z : Sph) : translate a (translate (-a) z) = z := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe w =>
    change OnePoint.some (w + -a + a) = OnePoint.some w
    congr 1
    ring

theorem translate_cancel (a : ℂ) (z : Sph) : translate (-a) (translate a z) = z := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe w =>
    change OnePoint.some (w + a + -a) = OnePoint.some w
    congr 1
    ring

/-- The part of `c` up to its first visit of `x + E`, read through the translation by `-x`. -/
theorem exists_exit_clock {c d : Curve} {x : ℝ} {E : Set Sph} (hc : c.Simple)
    (h0 : c.start = realPt x) (hE : IsClosed E) (h0E : pt 0 ∉ E)
    (hd : d = ((c.map (translate (-(x : ℂ)))).through E).map (translate (x : ℂ))) :
    d.Simple ∧ ∃ φ ψ T, ArcClock c.run d φ ψ T ∧ (T < 1 → translate (-(x : ℂ)) (c.run T) ∈ E) := by
  have hcont : ∀ a : ℂ, Continuous (translate a) := N5_2.continuous_translate
  have hi1 : Function.Injective (translate (-(x : ℂ))) := fun z w h =>
    (translate_neg_cancel x z).symm.trans ((congrArg (translate (x : ℂ)) h).trans
      (translate_neg_cancel x w))
  have hi2 : Function.Injective (translate (x : ℂ)) := fun z w h =>
    (translate_cancel x z).symm.trans ((congrArg (translate (-(x : ℂ))) h).trans
      (translate_cancel x w))
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hcr : ContinuousOn c.run (Icc 0 1) := (N17_2Window.continuous_run c).continuousOn
  let d₁ : Curve := c.map (translate (-(x : ℂ)))
  obtain ⟨hs₁, ht₁⟩ := map_simple_trace (c := c) (g := translate (-(x : ℂ))) isCompact_univ
    (subset_univ _) (hcont _).continuousOn hi1.injOn hc
  have h01 : d₁.run 0 = translate (-(x : ℂ)) (c.run 0) :=
    start_map_eq (c := c) isCompact_univ (subset_univ _) (hcont (-(x : ℂ))).continuousOn
  obtain ⟨σ, ρ, C⟩ := exists_arcClock (X := fun t => translate (-(x : ℂ)) (c.run t))
    ((hcont _).comp_continuousOn hcr) (fun s hs t ht h => hc hs ht (hi1 h)) hs₁
    ⟨zero_lt_one, le_rfl⟩ h01
    (ht₁.trans (image_image (translate (-(x : ℂ))) c.run (Icc 0 1)))
  have hr1 : ∀ t ∈ Icc (0 : ℝ) 1, d₁.run t = translate (-(x : ℂ)) (c.run (σ t)) := C.run
  have hx0 : d₁.run 0 = pt 0 := by
    have h1 : c.run 0 = realPt x := h0
    rw [h01, h1]
    change OnePoint.some ((x : ℂ) + -(x : ℂ)) = OnePoint.some 0
    congr 1
    ring
  have hT₁0 : 0 < d₁.firstTime E := firstTime_pos hE (by rw [hx0]; exact h0E)
  have hT₁1 : d₁.firstTime E ≤ 1 := (N4_1.firstTime_mem d₁ E).2
  have hT₁m : d₁.firstTime E ∈ Icc (0 : ℝ) 1 := ⟨hT₁0.le, hT₁1⟩
  have hes : (d₁.through E).Simple := N4_5B.simple_part hs₁ le_rfl hT₁0 hT₁1
  have het : (d₁.through E).trace = d₁.run '' Icc 0 (d₁.firstTime E) :=
    N15_1.trace_part d₁ le_rfl hT₁0.le hT₁1
  obtain ⟨hds, hdt⟩ := map_simple_trace (c := d₁.through E) (g := translate (x : ℂ))
    isCompact_univ (subset_univ _) (hcont _).continuousOn hi2.injOn hes
  have hT0 : 0 < σ (d₁.firstTime E) := by
    have h := C.mono h0m hT₁m hT₁0
    rwa [C.zero] at h
  have hT : σ (d₁.firstTime E) ∈ Ioc (0 : ℝ) 1 := ⟨hT0, (C.maps _ hT₁m).2⟩
  have hd0 : ((d₁.through E).map (translate (x : ℂ))).run 0 = c.run 0 := by
    have h1 : ((d₁.through E).map (translate (x : ℂ))).run 0 =
        translate (x : ℂ) (d₁.through E).start :=
      start_map_eq (c := d₁.through E) isCompact_univ (subset_univ _)
        (hcont (x : ℂ)).continuousOn
    have h2 : (d₁.through E).start = translate (-(x : ℂ)) (c.run 0) :=
      (start_through_eq d₁ E).trans h01
    rw [h1, h2]
    exact translate_neg_cancel x _
  have hdT : ((d₁.through E).map (translate (x : ℂ))).trace =
      c.run '' Icc 0 (σ (d₁.firstTime E)) := by
    rw [hdt, het]
    ext y
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      have htm : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hT₁1⟩
      refine ⟨σ t, ⟨(C.maps t htm).1, C.mono.monotoneOn htm hT₁m ht.2⟩, ?_⟩
      rw [hr1 t htm]
      exact (translate_neg_cancel x _).symm
    · rintro ⟨u, hu, rfl⟩
      have hum : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans hT.2⟩
      have hr : ρ u ≤ d₁.firstTime E := by
        by_contra hlt
        have h := C.mono hT₁m (C.maps' u hum) (not_le.1 hlt)
        rw [C.right u hum] at h
        exact absurd hu.2 (not_le.2 h)
      refine ⟨d₁.run (ρ u), ⟨ρ u, ⟨(C.maps' u hum).1, hr⟩, rfl⟩, ?_⟩
      rw [hr1 _ (C.maps' u hum), C.right u hum]
      exact translate_neg_cancel x _
  have hde : d = (d₁.through E).map (translate (x : ℂ)) := hd
  rw [hde]
  obtain ⟨φ, ψ, hφ⟩ := exists_arcClock hcr hc hds hT hd0 hdT
  refine ⟨hds, φ, ψ, _, hφ, fun hlt => ?_⟩
  have h1 : d₁.firstTime E < 1 := lt_of_le_of_ne hT₁1 fun h => hlt.ne (by rw [h]; exact C.one)
  have h2 := run_firstTime_mem hE h1
  rw [hr1 _ hT₁m] at h2
  exact h2

/-- A continuous lift of the secant angles is fixed by its principal values from the root. -/
theorem boundarySecants_unique {v : ℝ → ℂ} {a₁ a₂ : ℝ → ℝ → ℝ}
    (h1 : liftedSecants (Ico 0 1) v a₁ ∧ ∀ t ∈ Ioo (0 : ℝ) 1, a₁ 0 t = (v t - v 0).arg)
    (h2 : liftedSecants (Ico 0 1) v a₂ ∧ ∀ t ∈ Ioo (0 : ℝ) 1, a₂ 0 t = (v t - v 0).arg) :
    ∀ p ∈ secantDomain (Ico (0 : ℝ) 1), a₁ p.1 p.2 = a₂ p.1 p.2 := by
  intro p hp
  let D := secantDomain (Ico (0 : ℝ) 1)
  have hdiff_cont : ContinuousOn (fun q : ℝ × ℝ => a₁ q.1 q.2 - a₂ q.1 q.2) D :=
    h1.1.1.sub h2.1.1
  have hdiff_int : ∀ q ∈ D, ∃ j : ℤ, a₁ q.1 q.2 - a₂ q.1 q.2 = j * fullTurn := by
    intro q hq
    have ha1 := h1.1.2 q hq
    have ha2 := h2.1.2 q hq
    obtain ⟨n₁, hn₁⟩ := N4_5X.argOf_sub_mem_TT ha1
    obtain ⟨n₂, hn₂⟩ := N4_5X.argOf_sub_mem_TT ha2
    refine ⟨n₁ - n₂, ?_⟩
    have e1 : (n₁ : ℝ) * fullTurn = a₁ q.1 q.2 - (v q.2 - v q.1).arg := by
      simpa [fullTurn, zsmul_eq_mul] using hn₁
    have e2 : (n₂ : ℝ) * fullTurn = a₂ q.1 q.2 - (v q.2 - v q.1).arg := by
      simpa [fullTurn, zsmul_eq_mul] using hn₂
    push_cast
    linarith
  have h0p : (0, p.2) ∈ D := ⟨⟨le_rfl, zero_lt_one⟩, hp.2.1, lt_of_le_of_lt hp.1.1 hp.2.2⟩
  have heq := N29_1.connected_turn_constant secantDomain_Ico_convex.isPreconnected
    hdiff_cont hdiff_int hp h0p
  have hp2 : p.2 ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hp.1.1 hp.2.2, hp.2.1.2⟩
  rw [h1.2 p.2 hp2, h2.2 p.2 hp2, sub_self] at heq
  exact sub_eq_zero.1 heq

/-- A curve on the clock of an initial part of `c` has the corresponding initial part of the
passage of `c`; `c` may touch the boundary. -/
theorem monoSubPassage_of_clock {k θ : ℝ} {c d : Curve} {φ ψ : ℝ → ℝ} {T : ℝ}
    (hc : c.Simple) (hd : d.Simple) (hfin : ∀ t ∈ Ico (0 : ℝ) 1, c.run t ≠ pole)
    (h0 : (value (c.run 0)).im = 0) (him : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ (value (c.run t)).im)
    (C : ArcClock c.run d φ ψ T) :
    MonoSubPassage (boundaryPassage k θ d) (boundaryPassage k θ c) φ ψ T := by
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hlt : ∀ t ∈ Ico (0 : ℝ) 1, φ t < 1 := fun t ht =>
    ((C.mono ⟨ht.1, ht.2.le⟩ h1m ht.2).trans_eq C.one).trans_le C.hT.2
  have hm : ∀ t ∈ Ico (0 : ℝ) 1, φ t ∈ Ico (0 : ℝ) 1 := fun t ht =>
    ⟨(C.maps t ⟨ht.1, ht.2.le⟩).1, hlt t ht⟩
  have hp : ∀ t ∈ Ioo (0 : ℝ) 1, φ t ∈ Ioo (0 : ℝ) 1 := fun t ht => by
    have h := C.mono h0m ⟨ht.1.le, ht.2.le⟩ ht.1
    rw [C.zero] at h
    exact ⟨h, hlt t ⟨ht.1.le, ht.2⟩⟩
  have hci : InjOn c.run (Icc 0 1) := hc
  have hdi : InjOn d.run (Icc 0 1) := hd
  obtain ⟨hl, ha, -⟩ := boundaryPassage_spec (k := k) (θ := θ) hfin
    (hci.mono Ico_subset_Icc_self) h0 him
  obtain ⟨hl', ha', -⟩ := boundaryPassage_spec (k := k) (θ := θ) (c := d)
    (fun t ht => by rw [C.run t ⟨ht.1, ht.2.le⟩]; exact hfin _ (hm t ht))
    (hdi.mono Ico_subset_Icc_self) (by rw [C.run 0 h0m, C.zero]; exact h0)
    (fun t ht => by rw [C.run t ⟨ht.1.le, ht.2.le⟩]; exact him _ (hp t ht))
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1,
      (boundaryPassage k θ d).pos t = (boundaryPassage k θ c).pos (φ t) := fun t ht =>
    congrArg value (C.run t ht)
  refine ⟨C.hT, rfl, rfl, rfl, C.zero, C.one, C.cont, C.mono, C.cont', C.mono', C.left, C.right,
    hpos, fun s t hs hst ht => ?_⟩
  have hc2 : ContinuousOn (fun p : ℝ × ℝ => (φ p.1, φ p.2)) (secantDomain (Ico 0 1)) :=
    (C.cont.comp continuousOn_fst fun p hp => ⟨hp.1.1, hp.1.2.le⟩).prodMk
      (C.cont.comp continuousOn_snd fun p hp => ⟨hp.2.1.1, hp.2.1.2.le⟩)
  have hm2 : MapsTo (fun p : ℝ × ℝ => (φ p.1, φ p.2)) (secantDomain (Ico 0 1))
      (secantDomain (Ico 0 1)) := fun p hp =>
    ⟨hm _ hp.1, hm _ hp.2.1, C.mono ⟨hp.1.1, hp.1.2.le⟩ ⟨hp.2.1.1, hp.2.1.2.le⟩ hp.2.2⟩
  have h2 : liftedSecants (Ico 0 1) (boundaryPassage k θ d).pos
      (fun s t => (boundaryPassage k θ c).arg (φ s) (φ t)) := by
    refine ⟨hl.1.comp hc2 hm2, fun p hp => ?_⟩
    have h := hl.2 _ (hm2 hp)
    rw [hpos p.1 ⟨hp.1.1, hp.1.2.le⟩, hpos p.2 ⟨hp.2.1.1, hp.2.1.2.le⟩]
    exact h
  have h3 : ∀ t ∈ Ioo (0 : ℝ) 1, (boundaryPassage k θ c).arg (φ 0) (φ t) =
      ((boundaryPassage k θ d).pos t - (boundaryPassage k θ d).pos 0).arg := fun t ht => by
    have h := ha (φ t) (hp t ht)
    rw [hpos t ⟨ht.1.le, ht.2.le⟩, hpos 0 h0m, C.zero]
    exact h
  exact boundarySecants_unique ⟨hl', ha'⟩ ⟨h2, h3⟩ (s, t)
    ⟨⟨hs, hst.trans ht⟩, ⟨hs.trans hst.le, ht⟩, hst⟩

/-- The visible part of `c` in a cap at `x`: it is an initial part of the passage of `c`, and it
contains every time up to which `c` stays inside the cap. -/
theorem exists_exit_passage {k θ x : ℝ} {c d : Curve} {B : Cap} (hB : B.valid) (hc : c.Simple)
    (h0 : c.start = realPt x) (htr : c.trace ⊆ closure half)
    (hfin : ∀ t ∈ Ico (0 : ℝ) 1, c.run t ≠ pole)
    (hd : d = ((c.map (translate (-(x : ℂ)))).through B.edge.trace).map (translate (x : ℂ))) :
    ∃ φ ψ T, MonoSubPassage (boundaryPassage k θ d) (boundaryPassage k θ c) φ ψ T ∧
      (∀ t ∈ Icc (0 : ℝ) 1, d.run t = c.run (φ t)) ∧
      ∀ s < (1 : ℝ), (∀ u ∈ Ioc (0 : ℝ) s,
        (boundaryPassage k θ c).pos u - (x : ℂ) ∈ points B.inside) → s < T := by
  obtain ⟨hds, φ, ψ, T, C, hhit⟩ := exists_exit_clock hc h0
    (N4_1.isCompact_trace B.edge).isClosed (zero_notMem_edge hB) hd
  have h0i : (value (c.run 0)).im = 0 := by
    rw [show c.run 0 = realPt x from h0]
    exact Complex.ofReal_im x
  refine ⟨φ, ψ, T, monoSubPassage_of_clock hc hds hfin h0i (fun t ht =>
    im_value_nonneg (htr ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩) (hfin t ⟨ht.1.le, ht.2⟩)) C, C.run,
    fun s hs hcap => ?_⟩
  by_contra hle
  have hTs := not_lt.1 hle
  have hT1 := hTs.trans_lt hs
  have h1 : value (c.run T) - (x : ℂ) ∈ points B.inside := hcap T ⟨C.hT.1, hTs⟩
  have h2 : translate (-(x : ℂ)) (c.run T) = pt (value (c.run T) - (x : ℂ)) := by
    have h3 := N74_1Full.pt_value (hfin T ⟨C.hT.1.le, hT1⟩)
    have h4 : translate (-(x : ℂ)) (pt (value (c.run T))) = pt (value (c.run T) - (x : ℂ)) := by
      change OnePoint.some (value (c.run T) + -(x : ℂ)) = OnePoint.some (value (c.run T) - (x : ℂ))
      rw [sub_eq_add_neg]
    rwa [h3] at h4
  have h5 : pt (value (c.run T) - (x : ℂ)) ∈ frontier (onSphere B.inside) := by
    rw [N4_1.frontier_of_valid hB, ← h2]
    exact Or.inl (hhit hT1)
  rw [(N4_1.isOpen_onSphere _).frontier_eq] at h5
  exact h5.2 ⟨_, h1, rfl⟩

end IGBlueprint.Lib.N27_4
