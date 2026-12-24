import IGBlueprint.Lib.N11_4TrimGeomParts
import IGBlueprint.Lib.N11_4Access
import IGBlueprint.Lib.N11_4TrimAltParts
import IGBlueprint.Lib.N11_4MiddleChart
import IGBlueprint.Lib.N14_1RecordRead

/-! # Node 11.4: the three points of `EndsAt`

The closed set cut out for the alternative chord stays connected when one of the three marked points is
removed, so each of the three points has only one preimage under the chart of its region, and the region is
locally connected there.  At an end point of the half plane the closings of that end pass through the point;
what remains of them is still joined to the boundary, through the closings of the other end or along the
trimmed flank itself. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

noncomputable section

namespace IGBlueprint.Lib.N11_4
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg IGBlueprint.Lib.N11_4F
  IGBlueprint.Lib.N11_4BorelChart

namespace Choice

/-! ## Local connectivity from the punctured boundary -/

theorem localAt_empty (p : Sph) : LocalAt (∅ : Region) p := by
  intro s _
  refine ⟨∅, empty_subset _, ?_, isPreconnected_empty⟩
  rw [nhdsWithin_empty]
  exact mem_bot

/-- A point of the complement has one preimage when the complement stays connected without it. -/
theorem localAt_of_punctured {F U : Region} (hF : IsClosed F) (hU : IsComp Fᶜ U) {f : SphereMap}
    (hf : Extended f half U) {p : Sph} (hpF : p ∈ F) (hp : IsPreconnected (F \ {p})) :
    LocalAt U p := by
  by_cases hc : p ∈ closure U
  swap
  · intro s _
    refine ⟨∅, empty_subset _, ?_, isPreconnected_empty⟩
    rw [mem_closure_iff_nhdsWithin_neBot, not_neBot] at hc
    rw [hc]
    exact mem_bot
  have himg : closure U ⊆ f '' closure half := by
    have hK : IsCompact (f '' closure half) := isClosed_closure.isCompact.image_of_continuousOn hf.2
    refine closure_minimal ?_ hK.isClosed
    rw [← hf.1.2.2.1.image_eq]
    exact image_mono subset_closure
  obtain ⟨v, hv, rfl⟩ := himg hc
  exact localAt_of_unique hf hv fun u hu e => preimage_unique hF hU hf hpF hp hu hv e rfl

/-! ## Sub-arcs -/

theorem part_eq_raw (c : Curve) {a b : ℝ} (ha : a ∈ unitInterval) (hb : b ∈ unitInterval) :
    ∃ q : RawCurve, (∀ u : unitInterval, q u = c.run (a + (b - a) * u)) ∧ c.part a b = Curve.ofRaw q := by
  have hmem : ∀ u : unitInterval, a + (b - a) * (u : ℝ) ∈ unitInterval := fun u => by
    obtain ⟨u0, u1⟩ := u.2
    constructor
    · nlinarith [mul_nonneg ha.1 (sub_nonneg.2 u1), mul_nonneg hb.1 u0]
    · nlinarith [mul_le_mul_of_nonneg_right ha.2 (sub_nonneg.2 u1), mul_le_mul_of_nonneg_right hb.2 u0]
  have hc : Continuous fun u : unitInterval => c.run (a + (b - a) * u) :=
    (N1_2.continuousOn_run c).comp_continuous (by fun_prop) hmem
  refine ⟨⟨_, hc⟩, fun u => rfl, ?_⟩
  exact N1_2.ofFun_eq_ofRaw fun u => rfl

theorem trace_ofRaw_eq (q : RawCurve) : (Curve.ofRaw q).trace = range q :=
  Subset.antisymm
    (N17_2Comp.trace_ofRaw_subset (isCompact_range q.continuous).isClosed fun u => mem_range_self u)
    (N17_2Ends.range_subset_trace_ofRaw q)

theorem trace_part_zero (c : Curve) {σ : ℝ} (hσ : σ ∈ unitInterval) :
    (c.part 0 σ).trace = c.run '' Icc 0 σ := by
  obtain ⟨q, hq, e⟩ := part_eq_raw c (a := 0) ⟨le_rfl, zero_le_one⟩ hσ
  rw [e, trace_ofRaw_eq]
  ext y
  constructor
  · rintro ⟨u, rfl⟩
    rw [hq u, sub_zero, zero_add]
    exact ⟨_, ⟨mul_nonneg hσ.1 u.2.1, mul_le_of_le_one_right hσ.1 u.2.2⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    rcases hσ.1.eq_or_lt with h0 | h0
    · refine ⟨0, ?_⟩
      have : t = 0 := le_antisymm (h0 ▸ ht.2) ht.1
      rw [hq, this, ← h0]
      simp
    · refine ⟨⟨t / σ, div_nonneg ht.1 h0.le, (div_le_one h0).2 ht.2⟩, ?_⟩
      rw [hq, sub_zero, zero_add]
      show c.run (σ * (t / σ)) = c.run t
      rw [mul_div_cancel₀ _ h0.ne']

/-! ## The end points -/

theorem zero_notMem_half : pt 0 ∉ half := by
  rintro ⟨z, hz, h⟩
  obtain rfl : z = 0 := OnePoint.coe_injective h
  exact lt_irrefl (0 : ℝ) hz

theorem pole_notMem_half : pole ∉ half := by
  rintro ⟨z, -, h⟩
  exact OnePoint.coe_ne_infty z h

theorem turn_zero_notMem (e : End) : e.turn (pt 0) ∉ half := by
  rcases turn_zero e with h | h <;> rw [h]
  exacts [zero_notMem_half, pole_notMem_half]

theorem turn_pole_eq {e e' : End} (h : e ≠ e') : e.turn pole = e'.turn (pt 0) := by
  have h1 : exchange (pt 0) = pole := by
    show dilation (-1) (invert (pt 0)) = pole
    rw [show invert (pt 0) = pole from if_pos rfl]
    rfl
  have h2 : exchange pole = pt 0 := by
    show pt (((-1 : ℝ) : ℂ) * 0) = pt 0
    rw [mul_zero]
  cases e <;> cases e'
  · exact absurd rfl h
  · show pole = exchange (pt 0)
    rw [h1]
  · show exchange pole = pt 0
    rw [h2]
  · exact absurd rfl h

theorem turn_pole_notMem (e : End) : e.turn pole ∉ half := by
  cases e
  · rw [turn_pole_eq (e' := .top) (by decide)]
    exact turn_zero_notMem _
  · rw [turn_pole_eq (e' := .bottom) (by decide)]
    exact turn_zero_notMem _

theorem turn_injective (e : End) : Function.Injective e.turn := fun a b h => by
  have := congrArg e.turn h
  rwa [turn_turn_end, turn_turn_end] at this

theorem dil_pole (r : ℝ) : dilation r pole = pole := rfl

theorem dil_pt (r : ℝ) (z : ℂ) : dilation r (pt z) = pt ((r : ℂ) * z) := rfl

theorem dil_zero_pt (r : ℝ) : dilation r (pt 0) = pt 0 := by rw [dil_pt, mul_zero]

theorem dil_fix_end (r : ℝ) (e : End) : dilation r (e.turn (pt 0)) = e.turn (pt 0) := by
  rcases turn_zero e with h | h <;> rw [h]
  exacts [dil_zero_pt r, dil_pole r]

theorem dil_fix_far (r : ℝ) (e : End) : dilation r (e.turn pole) = e.turn pole := by
  cases e
  · rw [turn_pole_eq (e' := .top) (by decide)]
    exact dil_fix_end _ _
  · rw [turn_pole_eq (e' := .bottom) (by decide)]
    exact dil_fix_end _ _

theorem dil_injective {r : ℝ} (hr : r ≠ 0) : Function.Injective (dilation r) :=
  (dilationHomeo hr).injective

theorem dil_mem_half {r : ℝ} (hr : 0 < r) (z : Sph) : dilation r z ∈ half ↔ z ∈ half :=
  dilationHomeo_mem_half hr z

theorem reach_image {r : ℝ} (hr : 0 < r) {w : Sph} {T : Set Sph} (hT : Reach w T) :
    Reach (dilation r w) (dilation r '' T) := by
  rintro _ ⟨y, hy, rfl⟩ hne
  have hyw : y ≠ w := fun e => hne (e ▸ rfl)
  obtain ⟨C, hC, hCp, hyC, q, hq, hqh⟩ := hT y hy hyw
  refine ⟨dilation r '' C, ?_, hCp.image _ (N17_2Rev.continuous_dilation hr).continuousOn,
    mem_image_of_mem _ hyC, dilation r q, mem_image_of_mem _ hq, fun c => hqh ((dil_mem_half hr q).1 c)⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨mem_image_of_mem _ (hC hx).1, fun c => (hC hx).2 (dil_injective hr.ne' c)⟩

/-- A connected set which avoids the point and meets the boundary. -/
theorem reach_of_connected {p : Sph} {T : Set Sph} (hT : IsPreconnected T) (hp : p ∉ T)
    (hw : (T ∩ halfᶜ).Nonempty) : Reach p T := by
  intro y hy _
  obtain ⟨q, hq, hqh⟩ := hw
  exact ⟨T, fun x hx => ⟨hx, fun e => hp (e ▸ hx)⟩, hT, hy, q, hq, hqh⟩

/-! ## The flank of the fixed chord behind its gate -/

/-- What is used of `farTail`: it is an initial part of a simple arc from the gate to the end point of `J`,
and it does not reach the other end point. -/
theorem farTail_facts (J : Junction) (κ : Shape) {c₀ : Curve} (hc : halfChord c₀) (hs : c₀.Simple)
    (D₀ : ℝ) (t : Side) (P : Piece) (hfin : (c₀.cutTo J.e (cutOf J κ t D₀)).finish ∈ half) :
    ∃ (d : Curve) (σ : ℝ), σ ∈ unitInterval ∧ d.Simple ∧
      d.start = (c₀.cutTo J.e (cutOf J κ t D₀)).finish ∧ d.finish = J.e.turn (pt 0) ∧
      J.e.turn pole ∉ d.trace ∧ farTail J κ c₀ D₀ t P = d.part 0 σ := by
  set Z := cutOf J κ t D₀ with hZ
  set a0 : Curve := (J.e.outward c₀).rev with ha0
  have ho : (J.e.outward c₀).Simple := by
    cases J.e
    · exact hs
    · exact N14_1.simple_rev hs
  have ha0s : a0.Simple := N14_1.simple_rev ho
  have hrs : ∀ c : Curve, c.rev.start = c.finish := fun c => N1_1J.part_start c 1 0
  have hrf : ∀ c : Curve, c.rev.finish = c.start := fun c => N1_1J.part_finish c 1 0
  have hends : a0.start = J.e.turn pole ∧ a0.finish = J.e.turn (pt 0) := by
    rw [ha0, hrs, hrf]
    cases J.e
    · exact ⟨hc.2.1, hc.1⟩
    · change c₀.rev.finish = exchange pole ∧ c₀.rev.start = exchange (pt 0)
      rw [hrf, hrs, hc.1, hc.2.1]
      have h1 := turn_pole_eq (e := .top) (e' := .bottom) (by decide)
      have h2 := turn_pole_eq (e := .bottom) (e' := .top) (by decide)
      exact ⟨h1.symm, h2⟩
  set τ := a0.firstTime Z with hτ
  have hτI : τ ∈ unitInterval := ⟨N2_9.firstTime_nonneg _ _, N2_9.firstTime_le_one _ _⟩
  have hcut : c₀.cutTo J.e Z = (a0.part τ 1).rev := by
    rw [← N14_1.cutToRead_eq J.e Z hs]
    rfl
  have h1I : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  set d := a0.part τ 1 with hd
  have hds : d.start = a0.run τ := N1_1J.part_start _ _ _
  have hdf : d.finish = a0.run 1 := N1_1J.part_finish _ _ _
  have haf : (c₀.cutTo J.e Z).finish = a0.run τ := by rw [hcut, hrf, hds]
  have hτ0 : τ ≠ 0 := fun e => by
    rw [haf, e] at hfin
    exact turn_pole_notMem J.e (hends.1 ▸ hfin)
  have hτ1 : τ ≠ 1 := fun e => by
    rw [haf, e] at hfin
    exact turn_zero_notMem J.e (hends.2 ▸ hfin)
  have hτlt : τ < 1 := lt_of_le_of_ne hτI.2 hτ1
  obtain ⟨q, hq, e⟩ := part_eq_raw a0 hτI h1I
  have hmem : ∀ u : unitInterval, τ + (1 - τ) * (u : ℝ) ∈ unitInterval := fun u => by
    obtain ⟨u0, u1⟩ := u.2
    constructor
    · nlinarith [mul_nonneg (sub_pos.2 hτlt).le u0, hτI.1]
    · nlinarith [mul_le_of_le_one_right (sub_pos.2 hτlt).le u1]
  have hqi : Function.Injective q := fun u v h => by
    rw [hq, hq] at h
    have := ha0s (hmem u) (hmem v) h
    exact Subtype.ext (mul_left_cancel₀ (sub_pos.2 hτlt).ne' (add_left_cancel this))
  have hdsimple : d.Simple := by
    rw [hd, e]
    exact N4_5B.simple_ofRaw hqi
  have hfar : J.e.turn pole ∉ d.trace := by
    rw [hd, e, trace_ofRaw_eq]
    rintro ⟨u, hu⟩
    rw [hq, ← hends.1] at hu
    have := ha0s (hmem u) ⟨le_rfl, zero_le_one⟩ hu
    have : τ = 0 := by
      nlinarith [mul_nonneg (sub_pos.2 hτlt).le u.2.1, hτI.1]
    exact hτ0 this
  refine ⟨d, d.firstTime (extendedLevel J.e (D₀ + P.off + 10 * J.L)),
    ⟨N2_9.firstTime_nonneg _ _, N2_9.firstTime_le_one _ _⟩, hdsimple, hds.trans haf.symm,
    hdf.trans hends.2, hfar, ?_⟩
  show ((c₀.cutTo J.e Z).rev.through _) = _
  rw [hcut, N14_1.rev_rev_curve]
  rfl

/-- The tail, with the end point of `J` removed. -/
theorem farTail_punctured (J : Junction) (κ : Shape) {c₀ : Curve} (hc : halfChord c₀) (hs : c₀.Simple)
    (D₀ : ℝ) (t : Side) (P : Piece) (hfin : (c₀.cutTo J.e (cutOf J κ t D₀)).finish ∈ half) :
    let b := farTail J κ c₀ D₀ t P
    IsPreconnected (b.trace \ {J.e.turn (pt 0)}) ∧ J.e.turn pole ∉ b.trace ∧
      (c₀.cutTo J.e (cutOf J κ t D₀)).finish ∈ b.trace ∧ b.finish ∈ b.trace := by
  intro b
  obtain ⟨d, σ, hσ, hds, hst, hfi, hfar, e⟩ := farTail_facts J κ hc hs D₀ t P hfin
  have htr : b.trace = d.run '' Icc 0 σ := by
    show (farTail J κ c₀ D₀ t P).trace = _
    rw [e, trace_part_zero d hσ]
  have hsub : Icc (0 : ℝ) σ ⊆ unitInterval := Icc_subset_Icc le_rfl hσ.2
  refine ⟨?_, ?_, ?_, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩⟩
  · by_cases hp : J.e.turn (pt 0) ∈ b.trace
    swap
    · rw [sdiff_singleton_eq_self hp, htr]
      exact isPreconnected_Icc.image _ ((N1_2.continuousOn_run d).mono hsub)
    rw [htr] at hp
    obtain ⟨s, hsI, es⟩ := hp
    have h1 : s = 1 := hds (hsub hsI) ⟨zero_le_one, le_rfl⟩ (es.trans hfi.symm)
    have hσ1 : σ = 1 := le_antisymm hσ.2 (h1 ▸ hsI.2)
    have eq : b.trace \ {J.e.turn (pt 0)} = d.run '' Ico 0 1 := by
      rw [htr, hσ1]
      ext y
      constructor
      · rintro ⟨⟨u, hu, rfl⟩, hne⟩
        refine ⟨u, ⟨hu.1, lt_of_le_of_ne hu.2 fun h => hne ?_⟩, rfl⟩
        rw [h]
        exact hfi
      · rintro ⟨u, hu, rfl⟩
        refine ⟨⟨u, ⟨hu.1, hu.2.le⟩, rfl⟩, fun h => hu.2.ne ?_⟩
        exact hds ⟨hu.1, hu.2.le⟩ ⟨zero_le_one, le_rfl⟩ (h.trans hfi.symm)
    rw [eq]
    exact isPreconnected_Ico.image _
      ((N1_2.continuousOn_run d).mono fun u hu => ⟨hu.1, hu.2.le⟩)
  · rw [htr]
    rintro ⟨u, hu, eu⟩
    exact hfar ⟨u, hsub hu, eu⟩
  · rw [htr, ← hst]
    exact ⟨0, ⟨le_rfl, hσ.1⟩, rfl⟩

/-! ## The closings of one end -/

theorem vPoint_mem_v (B : EndBox) (s t u : ℝ) : vPoint B s t u ∈ B.v := by
  refine ⟨_, ⟨⟨?_, ?_⟩, rfl⟩, rfl⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem v_subset_half {B : EndBox} (hB : B.valid) : B.v ⊆ half := by
  rintro _ ⟨z, ⟨hz, -⟩, rfl⟩
  exact hB.2.2 (mem_image_of_mem _ hz)

theorem link_subset_half {B : EndBox} (hB : B.valid) (e : End) (d : ℝ) (p q : Sph) :
    link B e d p q ⊆ half := by
  rintro _ ⟨u, -, rfl⟩
  exact (dil_mem_half (Real.exp_pos _) _).2 (v_subset_half hB (vPoint_mem_v _ _ _ _))

theorem gate_subset_half {P : Piece} (hB : P.X.B.valid) (e : End) (d : ℝ) : P.X.gate e d ⊆ half := by
  rintro _ ⟨w, hw, rfl⟩
  exact (dil_mem_half (Real.exp_pos _) _).2 (v_subset_half hB hw)

/-- The closings of an end do not pass through the other end point. -/
theorem far_notMem_closing {J : Junction} {κ : Shape} (h : FlankBoxes J κ) {c₀ : Curve}
    (hc : halfChord c₀) (hs : c₀.Simple) {D₀ D : ℝ} {t : Side} {c : Curve}
    (hg : OnGates J κ c₀ D₀ D t c) : J.e.turn pole ∉ closing J κ c₀ D₀ D t c := by
  unfold closing
  cases e : J.flank κ t with
  | none => exact notMem_empty _
  | some P =>
    have hB := h t P e
    have hfin : (c₀.cutTo J.e (cutOf J κ t D₀)).finish ∈ half := gate_subset_half hB _ _ (hg P e).1
    obtain ⟨-, hfar, -, hbf⟩ := farTail_punctured J κ hc hs D₀ t P hfin
    set b := farTail J κ c₀ D₀ t P with hb
    rintro (⟨y, hy, ey⟩ | hl)
    swap
    · exact turn_pole_notMem _ (link_subset_half hB _ _ _ _ hl)
    have hy' : y = J.e.turn pole :=
      dil_injective (Real.exp_pos _).ne' (ey.trans (dil_fix_far _ _).symm)
    subst hy'
    rcases hy with hy | ⟨r, hr⟩
    · exact hfar hy
    have h1 := congrArg J.e.turn hr
    simp only [turn_turn_end] at h1
    change dilation (r : ℝ) (J.e.turn b.finish) = pole at h1
    have h2 : J.e.turn b.finish = pole := by
      generalize J.e.turn b.finish = w at h1 ⊢
      induction w using OnePoint.rec with
      | infty => rfl
      | coe z => exact absurd h1 (OnePoint.coe_ne_infty _)
    have h3 := congrArg J.e.turn h2
    rw [turn_turn_end] at h3
    exact hfar (h3 ▸ hbf)

/-- What is left of the closings of an end without its end point is joined to the trimmed flank. -/
theorem near_closing {J : Junction} {κ : Shape} (h : FlankBoxes J κ) {c₀ : Curve}
    (hc : halfChord c₀) (hs : c₀.Simple) {D₀ D : ℝ} {t : Side} {c : Curve}
    (hg : OnGates J κ c₀ D₀ D t c) (hcp : IsPreconnected c.trace) (hpc : J.e.turn (pt 0) ∉ c.trace)
    {y : Sph} (hy : y ∈ closing J κ c₀ D₀ D t c) (hne : y ≠ J.e.turn (pt 0)) :
    ∃ C : Set Sph, C ⊆ (c.trace ∪ closing J κ c₀ D₀ D t c) \ {J.e.turn (pt 0)} ∧ IsPreconnected C ∧
      c.trace ⊆ C ∧ y ∈ C := by
  unfold closing at hy ⊢
  cases e : J.flank κ t with
  | none =>
    rw [e] at hy
    exact absurd hy (notMem_empty _)
  | some P =>
    rw [e] at hy
    have hB := h t P e
    obtain ⟨h0, h1⟩ := hg P e
    have hfin : (c₀.cutTo J.e (cutOf J κ t D₀)).finish ∈ half := gate_subset_half hB _ _ h0
    obtain ⟨hpre, -, hab, hbf⟩ := farTail_punctured J κ hc hs D₀ t P hfin
    set a := c₀.cutTo J.e (cutOf J κ t D₀) with ha
    set b := farTail J κ c₀ D₀ t P with hb
    set m := dilation (Real.exp (J.e.sign * (D - D₀))) with hm
    set p := J.e.turn (pt 0) with hp
    have htail : tailSet J κ c₀ D₀ t P = b.trace ∪ endRay J.e b.finish := rfl
    have hmp : m p = p := dil_fix_end _ _
    have hmi : Function.Injective m := dil_injective (Real.exp_pos _).ne'
    have hmc : Continuous m := N17_2Rev.continuous_dilation (Real.exp_pos _)
    have hph : p ∉ half := turn_zero_notMem _
    have hmf : m a.finish ∈ dilation (Real.exp (J.e.sign * (D + P.off))) '' P.X.B.v := by
      obtain ⟨w, hw, ew⟩ := h0
      refine ⟨w, hw, ?_⟩
      have hcomp : ∀ (r s : ℝ) (q : Sph),
          dilation (Real.exp r) (dilation (Real.exp s) q) = dilation (Real.exp (r + s)) q := by
        intro r s q
        induction q using OnePoint.rec with
        | infty => rfl
        | coe z =>
          show pt ((Real.exp r : ℂ) * ((Real.exp s : ℂ) * z)) = pt ((Real.exp (r + s) : ℂ) * z)
          rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
      rw [← ew, hm, hcomp]
      congr 2
      ring_nf
    set L := link P.X.B J.e (D + P.off) (m a.finish) (cutPoint J.e c) with hL
    set B := m '' (b.trace \ {p}) with hBdef
    have hLp : IsPreconnected L :=
      isPreconnected_Icc.image _ (continuous_linkPoint hB _ _ _ _).continuousOn
    have hBp : IsPreconnected B := hpre.image _ hmc.continuousOn
    have haL : m a.finish ∈ L := ⟨0, ⟨le_rfl, zero_le_one⟩, linkPoint_zero hB _ _ _ hmf⟩
    have haB : m a.finish ∈ B := ⟨a.finish, ⟨hab, fun e => hph (e ▸ hfin)⟩, rfl⟩
    have hcL : cutPoint J.e c ∈ L := ⟨1, ⟨zero_le_one, le_rfl⟩, linkPoint_one hB _ _ _ h1⟩
    set K := c.trace ∪ L ∪ B with hK
    have hKp : IsPreconnected K := by
      refine IsPreconnected.union (m a.finish) (Or.inr haL) haB ?_ hBp
      exact IsPreconnected.union (cutPoint J.e c) (cutPoint_mem_trace _ _) hcL hcp hLp
    have hBsub : B ⊆ m '' tailSet J κ c₀ D₀ t P :=
      image_mono (sdiff_subset.trans (htail ▸ subset_union_left))
    have hKsub : K ⊆ (c.trace ∪ (m '' tailSet J κ c₀ D₀ t P ∪ L)) \ {p} := by
      rintro x ((hx | hx) | hx)
      · exact ⟨Or.inl hx, fun e => hpc (e ▸ hx)⟩
      · exact ⟨Or.inr (Or.inr hx), fun e => hph (link_subset_half hB _ _ _ _ (e ▸ hx))⟩
      · refine ⟨Or.inr (Or.inl (hBsub hx)), fun ex => ?_⟩
        obtain ⟨u, hu, eu⟩ := hx
        exact hu.2 (hmi (eu.trans (ex.trans hmp.symm)))
    have hcK : c.trace ⊆ K := fun x hx => Or.inl (Or.inl hx)
    have hbB : ∀ x ∈ b.trace, m x = y → y ∈ K := fun x hx ex =>
      Or.inr ⟨x, ⟨hx, fun e => hne (by rw [← ex, show x = p from e, hmp])⟩, ex⟩
    rcases hy with ⟨x, hx, ex⟩ | hyL
    swap
    · exact ⟨K, hKsub, hKp, hcK, Or.inl (Or.inr hyL)⟩
    rw [htail] at hx
    rcases hx with hx | ⟨r, hr⟩
    · exact ⟨K, hKsub, hKp, hcK, hbB x hx ex⟩
    change J.e.turn (dilation (r : ℝ) (J.e.turn b.finish)) = x at hr
    have hww : J.e.turn (J.e.turn b.finish) = b.finish := turn_turn_end _ _
    generalize hw : J.e.turn b.finish = w at hr hww
    induction w using OnePoint.rec with
    | infty =>
      have : x = b.finish := by rw [← hr, ← hww]; rfl
      exact ⟨K, hKsub, hKp, hcK, hbB b.finish hbf (this ▸ ex)⟩
    | coe z =>
      change J.e.turn (dilation (r : ℝ) (pt z)) = x at hr
      change J.e.turn (pt z) = b.finish at hww
      have hz : z ≠ 0 := by
        rintro rfl
        rw [dil_zero_pt] at hr
        exact hne (by rw [← ex, ← hr]; exact hmp)
      have hr0 : (0 : ℝ) < (r : ℝ) := by
        refine lt_of_le_of_ne r.2.1 fun e0 => hne ?_
        rw [← ex, ← hr, ← e0, dil_pt, Complex.ofReal_zero, zero_mul]
        exact hmp
      set f : ℝ → Sph := fun s => m (J.e.turn (pt ((s : ℂ) * z))) with hf
      have hfc : Continuous f :=
        hmc.comp ((continuous_turn J.e).comp
          (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.mul continuous_const)))
      have hf1 : f 1 = m b.finish := by
        show m (J.e.turn (pt (((1 : ℝ) : ℂ) * z))) = m b.finish
        rw [Complex.ofReal_one, one_mul, hww]
      have hbne : b.finish ≠ p := fun e => by
        rw [← hww] at e
        exact hz (OnePoint.coe_injective (turn_injective J.e e))
      have h1K : f 1 ∈ K := hf1 ▸ Or.inr ⟨b.finish, ⟨hbf, hbne⟩, rfl⟩
      have h1I : (1 : ℝ) ∈ Icc (r : ℝ) 1 := ⟨r.2.2, le_rfl⟩
      refine ⟨f '' Icc (r : ℝ) 1 ∪ K, union_subset ?_ hKsub,
        IsPreconnected.union (f 1) (mem_image_of_mem _ h1I) h1K
          (isPreconnected_Icc.image _ hfc.continuousOn) hKp,
        hcK.trans subset_union_right, Or.inl ⟨r, ⟨le_rfl, r.2.2⟩, ?_⟩⟩
      · rintro _ ⟨s, hs1, rfl⟩
        have hmem : J.e.turn (pt ((s : ℂ) * z)) ∈ tailSet J κ c₀ D₀ t P := by
          rw [htail]
          refine Or.inr ⟨⟨s, hr0.le.trans hs1.1, hs1.2⟩, ?_⟩
          show J.e.turn (dilation s (J.e.turn b.finish)) = _
          rw [hw]
          rfl
        refine ⟨Or.inr (Or.inl ⟨_, hmem, rfl⟩), fun hfs => ?_⟩
        have h2 : J.e.turn (pt ((s : ℂ) * z)) = p := hmi (Eq.trans hfs hmp.symm)
        have h3 : pt ((s : ℂ) * z) = pt 0 := turn_injective J.e h2
        exact (mul_ne_zero (Complex.ofReal_ne_zero.2 (hr0.trans_le hs1.1).ne') hz)
          (OnePoint.coe_injective h3)
      · show m (J.e.turn (pt (((r : ℝ) : ℂ) * z))) = y
        rw [← ex, ← hr]
        rfl

/-- The closings of an end which has a label reach the boundary. -/
theorem closing_meets_wall {J : Junction} {κ : Shape} {c₀ : Curve} {D₀ D : ℝ} {t : Side} {c : Curve}
    {P : Piece} (e : J.flank κ t = some P) : (closing J κ c₀ D₀ D t c ∩ halfᶜ).Nonempty := by
  unfold closing
  rw [e]
  obtain ⟨x, hx, hxh⟩ := endRay_meets_compl J.e (farTail J κ c₀ D₀ t P).finish
  exact ⟨dilation (Real.exp (J.e.sign * (D - D₀))) x, Or.inl ⟨x, Or.inr hx, rfl⟩,
    fun h => hxh ((dil_mem_half (Real.exp_pos _) x).1 h)⟩

/-- A trimmed flank with the closings of the two ends, without one of the two end points. -/
theorem reach_flank {Jp Jq : Junction} {κ : Shape} (hp₀ : FlankBoxes Jp κ) (hq₀ : FlankBoxes Jq κ)
    (hne : Jp.e ≠ Jq.e) {c₀ : Curve} (hc : halfChord c₀) (hs : c₀.Simple)
    {Dp Dp' Dq Dq' : ℝ} {t : Side} {c : Curve} (gp : OnGates Jp κ c₀ Dp Dp' t c)
    (gq : OnGates Jq κ c₀ Dq Dq' t c) (hcs : c.Simple) (hpc : Jp.e.turn (pt 0) ∉ c.trace)
    (wall : ((c.trace ∪ closing Jp κ c₀ Dp Dp' t c ∪ closing Jq κ c₀ Dq Dq' t c) ∩ halfᶜ).Nonempty)
    (side : Jp.flank κ t ≠ none → Jq.flank κ t = none → (c.trace ∩ halfᶜ).Nonempty) :
    Reach (Jp.e.turn (pt 0))
      (c.trace ∪ closing Jp κ c₀ Dp Dp' t c ∪ closing Jq κ c₀ Dq Dq' t c) := by
  set p := Jp.e.turn (pt 0) with hp
  have hpq : p = Jq.e.turn pole := (turn_pole_eq hne.symm).symm
  set K := c.trace ∪ closing Jq κ c₀ Dq Dq' t c with hK
  have hKp : IsPreconnected K :=
    (clump_union_closing hq₀ gq (clump_trace c) Subset.rfl).connected.isPreconnected
  have hcp : IsPreconnected c.trace := (clump_trace c).connected.isPreconnected
  have hpK : p ∉ K := by
    rintro (h | h)
    · exact hpc h
    · exact far_notMem_closing hq₀ hc hs gq (hpq ▸ h)
  have hKw : (K ∩ halfᶜ).Nonempty := by
    cases eq : Jq.flank κ t with
    | some Q =>
      obtain ⟨x, hx, hxh⟩ := closing_meets_wall (c₀ := c₀) (D₀ := Dq) (D := Dq') (c := c) eq
      exact ⟨x, Or.inr hx, hxh⟩
    | none =>
      have eK : closing Jq κ c₀ Dq Dq' t c = ∅ := by
        unfold closing
        rw [eq]
      cases ep : Jp.flank κ t with
      | none =>
        have eP : closing Jp κ c₀ Dp Dp' t c = ∅ := by
          unfold closing
          rw [ep]
        rw [eP, eK, union_empty, union_empty] at wall
        obtain ⟨x, hx, hxh⟩ := wall
        exact ⟨x, Or.inl hx, hxh⟩
      | some Q =>
        obtain ⟨x, hx, hxh⟩ := side (by rw [ep]; simp) eq
        exact ⟨x, Or.inl hx, hxh⟩
  have hKsub : K ⊆ (c.trace ∪ closing Jp κ c₀ Dp Dp' t c ∪ closing Jq κ c₀ Dq Dq' t c) \ {p} := by
    intro x hx
    refine ⟨?_, fun e => hpK (e ▸ hx)⟩
    rcases hx with hx | hx
    · exact Or.inl (Or.inl hx)
    · exact Or.inr hx
  intro y hy hyp
  have hKwall : (K \ half).Nonempty := hKw
  have inK : y ∈ K → ∃ C ⊆ (c.trace ∪ closing Jp κ c₀ Dp Dp' t c ∪ closing Jq κ c₀ Dq Dq' t c) \ {p},
      IsPreconnected C ∧ y ∈ C ∧ (C \ half).Nonempty := fun h => ⟨K, hKsub, hKp, h, hKwall⟩
  rcases hy with (hy | hy) | hy
  · exact inK (Or.inl hy)
  swap
  · exact inK (Or.inr hy)
  obtain ⟨C, hC, hCp, hcC, hyC⟩ := near_closing hp₀ hc hs gp hcp hpc hy hyp
  have hstart : c.start ∈ c.trace := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  refine ⟨C ∪ K, union_subset (hC.trans ?_) hKsub,
    IsPreconnected.union c.start (hcC hstart) (Or.inl hstart) hCp hKp, Or.inl hyC, ?_⟩
  · exact sdiff_subset_sdiff_left subset_union_left
  · exact hKwall.mono (sdiff_subset_sdiff_left subset_union_right)

/-! ## The crossed box and the curve which closes it -/

theorem area_subset_half {B : EndBox} (hB : B.valid) : B.area ⊆ half := hB.2.2

theorem across_subset_area {B : EndBox} {x : Curve} (h : B.across x) : x.trace ⊆ B.area :=
  h.2.2.2.1.trans (image_mono fun _ hz => hz.1.1)

theorem v_w_ne {B : EndBox} (hB : B.valid) {p q : Sph} (hp : p ∈ B.v) (hq : q ∈ B.w) : p ≠ q := by
  rintro rfl
  obtain ⟨a, ⟨ha, ha0⟩, ea⟩ := hp
  obtain ⟨b, ⟨hb, hb2⟩, eb⟩ := hq
  have := hB.2.1 ha hb (ea.trans eb.symm)
  rw [this, hb2] at ha0
  norm_num at ha0

theorem vSeg_subset_v (B : EndBox) (s t : ℝ) : vSeg B s t ⊆ B.v := by
  rintro _ ⟨u, -, rfl⟩
  exact vPoint_mem_v _ _ _ _

/-- The curve drawn through the box, without the tip, is joined to the boundary. -/
theorem reach_midBase {B : EndBox} (hB : B.valid) {R x : Curve} (hR : R.start ∉ half)
    (hRv : R.finish ∈ B.v) (hx : B.across x) (cross : x.finish ∉ R.trace) :
    Reach x.finish (midBase B R x) := by
  set A := R.trace ∪ vSeg B (vHeight B R.finish) (vHeight B x.start) with hA
  have hAp : IsPreconnected A := by
    refine IsPreconnected.union R.finish ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩ ?_
      (clump_trace R).connected.isPreconnected
      (isPreconnected_Icc.image _ (N17_2Rev.continuous_dilation one_pos |>.comp continuous_id
        |> fun _ => ((continuous_vPoint hB).comp (by fun_prop : Continuous fun u : ℝ =>
          ((vHeight B R.finish, vHeight B x.start), u))).continuousOn))
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, (vPoint_vHeight hB hRv).1 _⟩
  have hxstart : x.start ∈ A := Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, (vPoint_vHeight hB hx.2.1).2 _⟩
  have hpA : x.finish ∉ A := by
    rintro (h | h)
    · exact cross h
    · exact v_w_ne hB (vSeg_subset_v _ _ _ h) hx.2.2.1 rfl
  have hAw : (A \ half).Nonempty := ⟨R.start, Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, hR⟩
  have hAsub : A ⊆ midBase B R x \ {x.finish} := fun y hy =>
    ⟨Or.inl hy, fun e => hpA (e ▸ hy)⟩
  intro y hy hne
  rcases hy with hy | ⟨s, hs, rfl⟩
  · exact ⟨A, hAsub, hAp, hy, hAw⟩
  have h1I : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have hs1 : s < 1 := lt_of_le_of_ne hs.2 fun e => hne (by rw [e]; rfl)
  have hsub : Icc (0 : ℝ) s ⊆ unitInterval := Icc_subset_Icc le_rfl hs.2
  refine ⟨x.run '' Icc 0 s ∪ A, union_subset ?_ hAsub,
    IsPreconnected.union x.start ⟨0, ⟨le_rfl, hs.1⟩, rfl⟩ hxstart
      (isPreconnected_Icc.image _ ((N1_2.continuousOn_run x).mono hsub)) hAp,
    Or.inl ⟨s, ⟨hs.1, le_rfl⟩, rfl⟩, hAw.mono (sdiff_subset_sdiff_left subset_union_right)⟩
  rintro _ ⟨u, hu, rfl⟩
  refine ⟨Or.inr ⟨u, hsub hu, rfl⟩, fun e => ?_⟩
  have := hx.1 (hsub hu) h1I e
  exact (hu.2.trans_lt hs1).ne this

/-! ## The three points -/

/-- The statement with the two things used of the fixed chord and the one clause on a flank with a label at
one end only. -/
theorem endsAt_of {J₀ J₁ : Junction} {x₀ : MidChord} {R : Curve} {z : MidRec}
    (h₀ : FlankBoxes J₀ .redraw) (h₁ : FlankBoxes J₁ .redraw) (hB : (J₀.box .redraw).F.box.valid)
    (hs : HalfFlanks x₀) (hs' : ∀ t, (x₀.c t).Simple) (hends : J₀.e ≠ J₁.e)
    (across : (J₀.box .redraw).F.box.across z.2.2)
    (flankSimple : ∀ t, (z.2.1 t).Simple)
    (flankOff : ∀ t, pt 0 ∉ (z.2.1 t).trace ∧ pole ∉ (z.2.1 t).trace)
    (boxOff : ∀ t, Disjoint (seenFlank J₀ J₁ x₀ z t) (seenBox J₀ J₁ z))
    (flankWall : ∀ t, J₀.flank .redraw t = none ∨ J₁.flank .redraw t = none →
      ((z.2.1 t).trace ∩ halfᶜ).Nonempty)
    (side : R.trace ∩ halfᶜ ⊆ J₀.e.turn '' (realPt '' Iio 0))
    (cross : (R.trace ∪ vSeg (J₀.box .redraw).F.box (vHeight (J₀.box .redraw).F.box R.finish)
      (vHeight (J₀.box .redraw).F.box z.2.2.start)) ∩ z.2.2.trace ⊆ {z.2.2.start})
    (fit : TrimFit J₀ J₁ .redraw x₀ R z) : EndsAt J₀ J₁ x₀ R z := by
  set κ : Shape := .redraw with hκ
  set B := (J₀.box κ).F.box with hBd
  set x := z.2.2 with hx
  let T : Option Side → Set Sph := fun o =>
    o.elim (dilation (Real.exp (midT J₀ J₁ κ z)) '' midBase B R x)
      fun t => dilation (Real.exp (midS J₁ κ z)) '' flankSet J₀ J₁ κ x₀ z t
  have hT : ∀ o, Hangs (T o) := by
    rintro (_ | t)
    · exact (hangs_midBase hB fit.first fit.joinR fit.joinx).dilate (Real.exp_pos _)
    · exact (hangs_flankSet h₀ h₁ fit t).dilate (Real.exp_pos _)
  have eK : trimK J₀ J₁ κ x₀ R z = halfᶜ ∪ ⋃ o, T o := by
    have e1 : closings J₀ J₁ κ x₀ z = ⋃ t, (closing J₀ κ (x₀.c t) x₀.D₀ z.1.1 t (z.2.1 t) ∪
        closing J₁ κ (x₀.c t) x₀.D₁ z.1.2 t (z.2.1 t)) := rfl
    have e2 : (⋃ o, T o) =
        (⋃ t, dilation (Real.exp (midS J₁ κ z)) '' (z.2.1 t).trace) ∪
          dilation (Real.exp (midT J₀ J₁ κ z)) '' midBase B R x ∪
          dilation (Real.exp (midS J₁ κ z)) '' closings J₀ J₁ κ x₀ z := by
      rw [iUnion_option, e1]
      simp only [T, Option.elim, flankSet, image_iUnion, image_union, iUnion_union_distrib]
      ac_rfl
    rw [e2]
    unfold trimK midK midCut
    simp only [union_assoc]
    rfl
  -- one point at a time
  have main : ∀ p : Sph, p ∈ trimK J₀ J₁ κ x₀ R z → p ∉ pt '' {z : ℂ | z.im < 0} →
      (∀ o, Reach p (T o)) → LocalAt (trimU J₀ J₁ κ x₀ R z) p := by
    intro p hpK hplow hreach
    by_cases hu : pt (midBasePoint J₁ κ) ∈ trimK J₀ J₁ κ x₀ R z
    · have : trimU J₀ J₁ κ x₀ R z = ∅ :=
        connectedComponentIn_eq_empty fun h => h hu
      rw [this]
      exact localAt_empty p
    obtain ⟨f, hf⟩ := exists_trimU_extended h₀ h₁ hB fit hu
    refine localAt_of_punctured (isClosed_trimK h₀ h₁ hB x₀ R z) ⟨_, hu, rfl⟩ hf hpK ?_
    rw [eK]
    exact punctured_preconnected hplow T hreach
  have hxa : x.trace ⊆ B.area := across_subset_area across
  have hxf : x.finish ∈ x.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have tip : LocalAt (trimU J₀ J₁ κ x₀ R z) (midTip J₀ J₁ κ z) := by
    have hph : midTip J₀ J₁ κ z ∈ half :=
      (dil_mem_half (Real.exp_pos _) _).2 (area_subset_half hB (hxa hxf))
    refine main _ ?_ ?_ ?_
    · rw [eK]
      exact Or.inr (mem_iUnion.2 ⟨none, mem_image_of_mem _ (Or.inr hxf)⟩)
    · rintro ⟨w, hw, e⟩
      obtain ⟨w', hw', e'⟩ := hph
      have : w' = w := OnePoint.coe_injective (e'.trans e.symm)
      exact absurd (this ▸ hw' : (0 : ℝ) < w.im) (not_lt.2 (le_of_lt hw))
    rintro (_ | t)
    · refine reach_image (Real.exp_pos _) (reach_midBase hB fit.first fit.joinR across fun h => ?_)
      have : x.finish = x.start := cross ⟨Or.inl h, hxf⟩
      exact v_w_ne hB across.2.1 across.2.2.1 this.symm
    · refine reach_of_connected (hT (some t)).connected.isPreconnected (fun h => ?_) (hT (some t)).wall
      exact (boxOff t).le_bot ⟨h, mem_image_of_mem _ (hxa hxf)⟩
  -- the two end points
  have endPt : ∀ J : Junction, (J = J₀ ∨ J = J₁) → LocalAt (trimU J₀ J₁ κ x₀ R z) (J.e.turn (pt 0)) := by
    intro J hJ
    set p := J.e.turn (pt 0) with hp
    have hph : p ∉ half := turn_zero_notMem _
    have hp01 : p = pt 0 ∨ p = pole := turn_zero J.e
    have hfix : ∀ r : ℝ, dilation r p = p := fun r => dil_fix_end r J.e
    refine main p (by rw [eK]; exact Or.inl hph) ?_ ?_
    · rcases hp01 with e | e <;> rw [e]
      · rintro ⟨w, hw, e'⟩
        rw [mem_setOf_eq, OnePoint.coe_injective e', Complex.zero_im] at hw
        exact lt_irrefl _ hw
      · rintro ⟨w, -, e'⟩
        exact OnePoint.coe_ne_infty w e'
    rintro (_ | t)
    · have hpm : p ∉ midBase B R x := by
        rintro ((h | h) | h)
        · obtain ⟨_, ⟨s, hs0, rfl⟩, es⟩ := side ⟨h, hph⟩
          have h1 : realPt s = J₀.e.turn p := by rw [← es, turn_turn_end]
          have h2 : J₀.e.turn p = pt 0 ∨ J₀.e.turn p = pole := by
            by_cases he : J.e = J₀.e
            · left
              rw [hp, he, turn_turn_end]
            · right
              rw [hp, ← turn_pole_eq (e := J₀.e) (e' := J.e) (Ne.symm he), turn_turn_end]
          rcases h2 with h2 | h2
          · have : (s : ℂ) = 0 := OnePoint.coe_injective (h1.trans h2)
            exact (ne_of_lt hs0) (Complex.ofReal_eq_zero.1 this)
          · exact OnePoint.coe_ne_infty _ (h1.trans h2)
        · exact hph (v_subset_half hB (vSeg_subset_v _ _ _ h))
        · exact hph (area_subset_half hB (hxa h))
      have hH := hangs_midBase hB fit.first fit.joinR fit.joinx
      have := reach_image (Real.exp_pos (midT J₀ J₁ κ z))
        (reach_of_connected hH.connected.isPreconnected hpm hH.wall)
      rwa [hfix] at this
    · have key : Reach p (flankSet J₀ J₁ κ x₀ z t) := by
        have hpc : p ∉ (z.2.1 t).trace := by
          rcases hp01 with e | e <;> rw [e]
          exacts [(flankOff t).1, (flankOff t).2]
        rcases hJ with rfl | rfl
        · exact reach_flank h₀ h₁ hends (hs t).1 (hs' t) (fit.gates₀ t) (fit.gates₁ t)
            (flankSimple t) hpc (fit.wall t) fun _ e => flankWall t (Or.inr e)
        · have eS : flankSet J₀ J κ x₀ z t = (z.2.1 t).trace ∪
              closing J κ (x₀.c t) x₀.D₁ z.1.2 t (z.2.1 t) ∪
              closing J₀ κ (x₀.c t) x₀.D₀ z.1.1 t (z.2.1 t) := by
            unfold flankSet
            rw [union_right_comm]
          have hw := fit.wall t
          rw [eS] at hw ⊢
          exact reach_flank h₁ h₀ hends.symm (hs t).1 (hs' t) (fit.gates₁ t) (fit.gates₀ t)
            (flankSimple t) hpc hw fun _ e => flankWall t (Or.inl e)
      have := reach_image (Real.exp_pos (midS J₁ κ z)) key
      rwa [hfix] at this
  exact ⟨tip, endPt J₀ (Or.inl rfl), endPt J₁ (Or.inr rfl)⟩

/-- **The statement on local connectivity at the three points.** -/
theorem endsStep : EndsStep := by
  intro J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st _ _ _ z R room g fit
  exact endsAt_of (flankBoxes st.ends.ok₀ .redraw) (flankBoxes st.ends.ok₁ .redraw)
    (box_valid st.ends.ok₀ st.allows₀).1 st.simple (fun t => (st.simple t).2) st.ends.other
    room.across room.flankSimple room.flankOff room.boxOff room.flankWall g.side g.cross fit

end Choice
end IGBlueprint.Lib.N11_4
