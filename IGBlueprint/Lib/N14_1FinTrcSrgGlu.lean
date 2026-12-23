import IGBlueprint.Lib.N14_1FinTrcSrgPic

/-!
# The forward comparison: gluing

`own_ext`: the exterior parts of a curve of the test are exterior pieces for its record. **`glue : Glue`**: for two left curves
`x`, `z` of the test with the same record, the curve with the exterior part of `z` at the bottom and the one of `x` at the top.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N11_3Fin
open IGBlueprint.Lib.N14_1FinTrcInn (Cross pic tm)

attribute [-instance] curveTopology

local notation "I" => unitInterval
local notation "ot" => N14_1FinTrcInn.oth

variable {n : ℕ} {G : End → EndBox} {U : End → Region} {x : Curve} {S T : End → ℝ}

/-- The exterior part by times. -/
theorem ext_trace (hG : ∀ e, (G e).valid) (h : Times n G x S T) (e : End) :
    (G e).toV (cen n e x) = seg (pic n e x) 0 (S e) ∧ ((G e).toV (cen n e x)).trace = pic n e x '' Icc 0 (S e) := by
  have q := h.cr e
  have c := (pic_ct n e x).continuousOn (s := I)
  have e1 : (G e).toV (cen n e x) = seg (pic n e x) 0 (S e) := by
    rw [N14_1FinTrcInn.cen_eq]; exact (q.pieces (hG e) c le_rfl q.S0 q.T1 le_rfl).2.2.1
  exact ⟨e1, by rw [e1, seg_trace c I0 (h.mS e), uIcc_of_le q.S0]⟩

/-- The points of the exterior parts and of the record are points of the curve. -/
theorem ext_sub (hG : ∀ e, (G e).valid) (h : Times n G x S T) (e : End) :
    ∀ p ∈ ((G e).toV (cen n e x)).trace, p ∈ (cen n e x).trace := by
  rw [(ext_trace hG h e).2, N14_1FinTrcInn.cen_eq, seg_trace (pic_ct _ _ _).continuousOn I0 I1, uIcc_of_le zero_le_one]
  exact image_mono (Icc_subset_Icc_right (h.mS e).2)

theorem read_sub (hG : ∀ e, (G e).valid) (h : Times n G x S T) : (reading n G x).trace ⊆ x.trace := by
  rw [h.read hG, seg_trace (N17_2Window.continuous_run x).continuousOn (h.mS _) (h.mS' _), uIcc_of_le h.bt]
  exact image_mono (Icc_subset_Icc (h.mS _).1 (h.mS' _).2)

/-- **The own exterior parts** are exterior pieces for the record. -/
theorem own_ext (hG : ∀ e, (G e).valid) (hc : x.start = pt 0 ∧ x.finish = pole) (hs : x.Simple)
    (hx : ∀ e, Pass (G e) (U e) (cen n e x)) (h : Times n G x S T) (e : End) :
    Ext0 (G e) (U e) (cen n e (reading n G x)) ((G e).toV (cen n e x)) := by
  have q := h.cr e
  have c := (pic_ct n e x).continuousOn (s := I)
  have o : S e ≤ 1 - S (ot e) := by linarith [h.ord e, q.ST]
  have hST : S e < T e := q.ST.lt_of_ne fun h => disjoint_left.1 (vw_disjoint (hG e)) q.v (h ▸ q.w)
  obtain ⟨e1, e2⟩ := ext_trace hG h e
  have inj := pic_injOn hs n e
  have rs : (cen n e (reading n G x)).start = pic n e x (S e) := by
    rw [h.record hG e]; exact (seg_ends c (h.mS e) (h.mS' _)).1
  refine ⟨?_, ?_, ?_, (hx e).ext.2, (hx e).out, ?_, fun p hp hp' => ?_⟩
  · rw [e1]
    refine simple_ofFun (seg_cont c I0 (h.mS e)) fun s hs' t ht' he => ?_
    have h1 := inj (mid_mem I0 (h.mS e) hs') (mid_mem I0 (h.mS e) ht') he
    have := h.Spos e
    simp only [zero_add, sub_zero] at h1
    exact mul_left_cancel₀ this.ne' h1
  · rw [e1, (seg_ends c I0 (h.mS e)).1]; exact (pic_ends hc n e).1
  · rw [e1, (seg_ends c I0 (h.mS e)).2, rs]
  · rw [e2]
    refine disjoint_left.2 ?_
    rintro _ ⟨r, hr, rfl⟩
    exact q.w_off r ⟨hr.1, hr.2.trans_lt hST⟩
  · rw [e2] at hp
    rw [h.record hG e, seg_trace c (h.mS e) (h.mS' _), uIcc_of_le o] at hp'
    obtain ⟨r, hr, rfl⟩ := hp
    obtain ⟨r', hr', he⟩ := hp'
    have h1 := inj ⟨(h.mS e).1.trans hr'.1, hr'.2.trans (h.mS' _).2⟩ ⟨hr.1, hr.2.trans (h.mS e).2⟩ he
    rw [rs, show r = S e by linarith [hr.2, hr'.1]]

/-- **Gluing.** -/
theorem glue : Glue := by
  refine ⟨1, le_rfl, fun a ha θ h0 h1 γ hγ G hG => ?_⟩
  obtain ⟨σ₀, hs, h⟩ := left_data ha h0 h1 hγ hG
  refine ⟨σ₀, hs, fun σ hσ hσ' => ⟨0, ⌈5 * a⌉₊, ENNReal.zero_ne_top, fun n hn x hx z hz lx lz hroom hr => ?_⟩⟩
  have d := h σ hσ hσ' n hn
  set U : End → Region := fun e => lextS σ a (turn e (γ e)) (G e) with hU
  have px : ∀ e, Pass (G e) (U e) (cen n e x) := fun e => (hx e).1
  have pz : ∀ e, Pass (G e) (U e) (cen n e z) := fun e => (hz e).1
  have cx : x.start = pt 0 ∧ x.finish = pole := ⟨lx.chord.1, lx.chord.2.1⟩
  have cz : z.start = pt 0 ∧ z.finish = pole := ⟨lz.chord.1, lz.chord.2.1⟩
  obtain ⟨S, T, t⟩ := exists_times d.valid d.area d.low lx.chord px
  obtain ⟨S', T', t'⟩ := exists_times d.valid d.area d.low lz.chord pz
  set E : End → Curve := fun e => match e with
    | .bottom => (G .bottom).toV (cen n .bottom z)
    | .top => (G .top).toV (cen n .top x) with hE
  have ext : ∀ e, Ext0 (G e) (U e) (cen n e (reading n G x)) (E e) := fun e => by
    cases e
    · rw [hr]; exact own_ext d.valid cz lz.simple pz t' .bottom
    · exact own_ext d.valid cx lx.simple px t .top
  have pts : ∀ e, ∀ p ∈ (E e).trace, ofP n e p ∈ x.trace ∨ ofP n e p ∈ z.trace := fun e p hp => by
    cases e
    · exact Or.inr (mem_cenP.1 (ext_sub d.valid t' .bottom p hp))
    · exact Or.inl (mem_cenP.1 (ext_sub d.valid t .top p hp))
  have dn := complete0 d.valid d.area d.low lx.chord lx.simple px ext fun e p hp =>
    (pts e p hp).elim (fun h => lx.chord.2.2 h) fun h => lz.chord.2.2 h
  set y := comp n E (reading n G x) with hy
  obtain ⟨S₂, T₂, t₂⟩ := exists_times d.valid d.area d.low dn.chord dn.pass
  refine ⟨y, fun e => ⟨dn.pass e, ?_⟩, ⟨dn.chord, dn.simple, dn.off _ lx.off fun e p hp h2 => ?_⟩, fun ζ i0 i1 hre hm => ?_, ?_, ?_⟩
  · rw [dn.same]; exact (hx e).2
  · rcases pts e p hp with h3 | h3
    · exact disjoint_left.1 (trace_off lx.chord lx.off) h3 h2
    · exact disjoint_left.1 (trace_off lz.chord lz.off) h3 h2
  · have hm := mem_cenP.1 hm
    have key : ofP n .bottom (logPoint ζ) ∈ z.trace → False := fun h2 => hroom .bottom ζ i0 i1 hre (mem_cenP.2 h2)
    rcases dn.pts _ hm with h2 | ⟨e, h2⟩
    · rw [hr] at h2; exact key (read_sub d.valid t' h2)
    · cases e
      · rw [toP_ofP] at h2
        exact key (mem_cenP.1 (ext_sub d.valid t' .bottom _ h2))
      · have h3 := flip_high (n := n) (e := .top) (d.low5 .top _ ((ext .top).out h2))
        rw [ofP_toP] at h3
        have h3 : high _ (toP n .bottom (ofP n .bottom (logPoint ζ))) := h3
        rw [toP_ofP, N14_1FinOvl.high_log] at h3
        linarith [(abs_le.1 hre).2, d.big]
  · rw [split_b d.valid t₂, split_b d.valid t, dn.same, dn.piece .top]
  · rw [split_t d.valid t₂, split_t d.valid t', dn.same, dn.piece .bottom, hr]

end IGBlueprint.Lib.N14_1FinTrc
