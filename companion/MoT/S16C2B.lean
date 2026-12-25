import MoT.S16C2A

/-!
# Piece 16.C2, proof, part 2: the second line crosses a lens once

`traversal_spec`: the traversal of a lens by the second line is a chord, its image under the projected chart is the part of the projected
second line in the projected lens, and it is the only curve in the closed half-plane with this image.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function

namespace MoT.S16C2

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below deck_zero_comp mem_range_of_notMem range_notMem_sides pk lineArc lineArc_mid Icc_cases)
open IGBlueprint.Lib.N29_7Fin (LiftOK Walls mem_clH ofReal_clH half_mem exists_walls)
open IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N77_2Fin
open MoT.S28K1

variable {a b c : Passage} {l : Lens} {S S' : ℝ}

/-- A point of the open band in the closed lens is in the lens. -/
theorem mem_dom (hS : Str a c) (hi : l.incident a c) {z : ℂ} (hz : pt (pk z) ∈ closure l.room) (h : z ∈ a.gapRegion c) :
    z ∈ points l.dom := by
  obtain ⟨hl, τ, σ, W⟩ := exists_walls hS.la hS.lc hi.1 hi.2.2
  have na : z ∉ range a.pos := by rintro ⟨t, rfl⟩; exact (range_notMem_sides hS.la t).1 h.1
  have nc : z ∉ range c.pos := by rintro ⟨t, rfl⟩; exact (range_notMem_sides hS.lc t).2 h.2
  obtain ⟨p, hp, e⟩ := hi.1.2.2.2.1.surjOn hz
  induction p using OnePoint.rec with
  | infty =>
    have e' : l.exit = pt (pk z) := e
    exact absurd (trace_pt hS.la (e' ▸ hi.2.2.1.2.1)) na
  | coe w =>
    by_cases hw : w = 0
    · have e' : l.entry = pt (pk z) := by rw [← e, hw]; rfl
      exact absurd (trace_pt hS.la (e' ▸ hi.2.2.1.1)) na
    · have hw' : w ∈ closure H \ {0} := ⟨mem_clH.2 (N1_1.mem_closure_half hp), hw⟩
      have e1 : z = l.liftMap w := N29_5Fin.pk_injective (OnePoint.coe_injective (e.symm.trans (hl.chart w hw')))
      rcases N29_7Fin.real_cases hw' with hH | ⟨y, rfl, hy | hy⟩
      · rw [e1]; exact hl.maps hH
      · exact absurd ⟨_, ((W.right y hy).symm.trans e1.symm)⟩ na
      · exact absurd ⟨_, ((W.left y hy).symm.trans e1.symm)⟩ nc

/-- A point of the second line which projects into the lens lies in the lens. -/
theorem mem_of_proj (h : Core a.pos b.pos) (hi : l.incident a (a.translate 1)) {t : ℝ} (hz : proj (b.pos t) ∈ proj '' points l.dom) :
    b.pos t ∈ points l.dom := by
  have hS := sec_next h
  obtain ⟨w, hw, e⟩ := hz
  have hg := inc_sub hi hw
  have ho := hS.proj_off hg
  rw [e] at ho
  have hb : b.pos t ∈ a.gapRegion (a.translate 1) := by
    constructor
    · by_contra hn
      exact ho.1 ⟨_, mem_range_of_notMem h.lf hn (h.lo.up h.lg t), rfl⟩
    · by_contra hn
      exact ho.2 ⟨_, mem_range_of_notMem (proper_deck h.lf 1) (h.hi.down h.lg t) hn, rfl⟩
  rwa [← (hS.injGap.mono hS.sub1) hg hb e]

/-- The times of the second line at the two ends of the lens. -/
structure Tms (b : Passage) (l : Lens) (S S' : ℝ) : Prop where
  h0 : 0 ≤ S
  lt : S < S'
  h1 : S' ≤ 1
  en : l.entry = pt (lineArc b.pos S)
  ex : l.exit = pt (lineArc b.pos S')
  mem : ∀ t ∈ Icc S S', pt (lineArc b.pos t) ∈ closure l.room
  only : ∀ t ∈ Ioo (0:ℝ) 1, b.pos (N29_5Fin.lt t) ∈ points l.dom → t ∈ Icc S S'
  dense : ∀ x y : ℝ, S ≤ x → x < y → y ≤ S' → ∃ t ∈ Ioo x y, t ∈ Ioo (0:ℝ) 1 ∧ b.pos (N29_5Fin.lt t) ∈ points l.dom

theorem exists_tms (h : Core a.pos b.pos) (hi : l.incident a (a.translate 1)) : ∃ S S', Tms b l S S' := by
  have hb := h.lg
  obtain ⟨hp, htr, -⟩ := cross_of_core h hi
  obtain ⟨S, hS, hSe⟩ := N29_5Fin.packed_point hb hp.1
  obtain ⟨S', hS', hSe'⟩ := N29_5Fin.packed_point hb hp.2.1
  have hle : S ≤ S' := by rw [hSe, hSe'] at hp; exact (N29_5Fin.precedes_iff hb hS hS').1 hp
  have hlt : S < S' := lt_of_le_of_ne hle fun h => N29_7Fin.entry_ne_exit hi.1 (by rw [hSe, hSe', h])
  rw [hSe, hSe', (N29_5Fin.between_eq hb hS hS' hlt).1] at htr
  have hin : ∀ t ∈ Icc S S', pt (lineArc b.pos t) ∈ closure l.room := fun t ht => by
    have h1 : pt (lineArc b.pos t) ∈ pt '' (lineArc b.pos '' Icc S S') := ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    rw [htr] at h1; exact h1.2
  refine ⟨S, S', hS.1, hlt, hS'.2, hSe, hSe', hin, fun t ht hd => ?_, fun x y hx hxy hy => ?_⟩
  · have h1 : pt (lineArc b.pos t) ∈ b.packedLine.trace ∩ closure l.room := by
      refine ⟨by rw [N29_5Fin.packed_trace hb]; exact ⟨_, ⟨t, Ioo_subset_Icc_self ht, rfl⟩, rfl⟩, subset_closure ?_⟩
      rw [lineArc_mid ht]; exact ⟨_, hd, rfl⟩
    rw [← htr] at h1
    obtain ⟨_, ⟨u, hu, rfl⟩, e⟩ := h1
    rwa [← N29_5Fin.lineArc_injOn hb ⟨hS.1.trans hu.1, hu.2.trans hS'.2⟩ (Ioo_subset_Icc_self ht) (OnePoint.coe_injective e)]
  · obtain ⟨x', h1, h2⟩ := exists_between hxy
    obtain ⟨y', h3, h4⟩ := exists_between h2
    have mx : x' ∈ Ioo (0:ℝ) 1 := ⟨(hS.1.trans hx).trans_lt h1, h2.trans_le (hy.trans hS'.2)⟩
    have my : y' ∈ Ioo (0:ℝ) 1 := ⟨mx.1.trans h3, h4.trans_le (hy.trans hS'.2)⟩
    obtain ⟨s, hs, hg⟩ := off_walls h (N29_5Fin.lt_strictMono mx my h3)
    obtain ⟨t, ht, rfl⟩ := N29_5Fin.exists_lt s
    have t1 := (N29_5Fin.lt_strictMono.lt_iff_lt mx ht).1 hs.1
    have t2 := (N29_5Fin.lt_strictMono.lt_iff_lt ht my).1 hs.2
    refine ⟨t, ⟨h1.trans t1, t2.trans h4⟩, ht, mem_dom (sec_next h).str hi ?_ hg⟩
    have := hin t ⟨hx.trans (h1.trans t1).le, (t2.trans h4).le.trans hy⟩
    rwa [lineArc_mid ht] at this

/-- The time inside the lens. -/
def tm (S S' u : ℝ) : ℝ := S + (S' - S) * u

theorem tm_mem (h : S < S') {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : tm S S' u ∈ Icc S S' := by
  have h' := sub_pos.2 h
  constructor
  · have := mul_nonneg h'.le hu.1; unfold tm; linarith
  · have := mul_le_of_le_one_right h'.le hu.2; unfold tm; linarith

theorem tm_mono (h : S < S') {u v : ℝ} (huv : u < v) : tm S S' u < tm S S' v := by
  have := mul_lt_mul_of_pos_left huv (sub_pos.2 h); unfold tm; linarith

theorem tm_surj (h : S < S') {t : ℝ} (ht : t ∈ Icc S S') : ∃ u ∈ Icc (0:ℝ) 1, tm S S' u = t := by
  have h' := sub_pos.2 h
  refine ⟨(t - S) / (S' - S), ⟨div_nonneg (sub_nonneg.2 ht.1) h'.le, (div_le_one h').2 (by linarith [ht.2])⟩, ?_⟩
  unfold tm; field_simp; ring

/-- **The part of the projected second line in the projected lens.** -/
theorem block_eq (h : Core a.pos b.pos) (hi : l.incident a (a.translate 1)) (hT : Tms b l S S') :
    (pj b).inBlock (proj '' points l.dom) = Curve.ofFun fun u => expPacked (pt (lineArc b.pos (tm S S' u))) := by
  obtain ⟨e, i, hc⟩ := exists_clk h.lg
  have mS : S ∈ Icc (0:ℝ) 1 := ⟨hT.h0, hT.lt.le.trans hT.h1⟩
  have mS' : S' ∈ Icc (0:ℝ) 1 := ⟨hT.h0.trans hT.lt.le, hT.h1⟩
  have hsub : Icc S S' ⊆ Icc 0 1 := Icc_subset_Icc hT.h0 hT.h1
  have hin : ∀ t ∈ Icc (0:ℝ) 1, (pj b).run (e t) ∈ proj '' points l.dom → t ∈ Icc S S' := fun t ht hm => by
    rcases Icc_cases ht with rfl | rfl | h'
    · rw [hc.e0, hc.run_zero] at hm
      obtain ⟨w, -, hw⟩ := hm
      exact absurd (OnePoint.coe_injective hw) (Complex.exp_ne_zero w)
    · rw [hc.e1, hc.run_one] at hm
      obtain ⟨w, -, hw⟩ := hm
      exact absurd hw (OnePoint.coe_ne_infty _)
    · rw [hc.run_mid h'] at hm
      exact hT.only t h' (mem_of_proj h hi hm)
  have hout : ∀ t ∈ Ioo (0:ℝ) 1, b.pos (N29_5Fin.lt t) ∈ points l.dom → e t ∈ (pj b).inRegion (proj '' points l.dom) := fun t ht hd =>
    ⟨hc.te (Ioo_subset_Icc_self ht), by show (pj b).run (e t) ∈ _; rw [hc.run_mid ht]; exact ⟨_, hd, rfl⟩⟩
  have hreg : ∀ t ∈ (pj b).inRegion (proj '' points l.dom), i t ∈ Icc S S' ∧ e (i t) = t := fun t ht => by
    have h1 := hc.ei t ht.1
    exact ⟨hin _ (hc.ti ht.1) (by rw [h1]; exact ht.2), h1⟩
  have hne : ((pj b).inRegion (proj '' points l.dom)).Nonempty := by
    obtain ⟨t, -, h1, h2⟩ := hT.dense S S' le_rfl hT.lt le_rfl
    exact ⟨_, hout t h1 h2⟩
  have hf : (pj b).firstIn (proj '' points l.dom) = e S := by
    refine IsGLB.csInf_eq ⟨fun t ht => ?_, fun m hm => ?_⟩ hne
    · obtain ⟨h1, h2⟩ := hreg t ht
      rw [← h2]; exact hc.me.monotoneOn mS (hsub h1) h1.1
    · by_contra hn
      have h1 : e S < min m (e S') := lt_min (not_le.1 hn) (hc.me mS mS' hT.lt)
      have h2 : min m (e S') ∈ Icc (0:ℝ) 1 := ⟨(hc.te mS).1.trans h1.le, (min_le_right _ _).trans (hc.te mS').2⟩
      have h3 : S < i (min m (e S')) := by have := hc.mi (hc.te mS) h2 h1; rwa [hc.ie S mS] at this
      have h4 : i (min m (e S')) ≤ S' := by
        have := hc.mi.monotoneOn h2 (hc.te mS') (min_le_right _ _); rwa [hc.ie S' mS'] at this
      obtain ⟨t, ht, h5, h6⟩ := hT.dense S _ le_rfl h3 h4
      have h7 := hc.me (Ioo_subset_Icc_self h5) (hc.ti h2) ht.2
      rw [hc.ei _ h2] at h7
      exact absurd (hm (hout t h5 h6)) (not_le.2 (h7.trans_le (min_le_left _ _)))
  have hl : (pj b).lastIn (proj '' points l.dom) = e S' := by
    refine IsLUB.csSup_eq ⟨fun t ht => ?_, fun m hm => ?_⟩ hne
    · obtain ⟨h1, h2⟩ := hreg t ht
      rw [← h2]; exact hc.me.monotoneOn (hsub h1) mS' h1.2
    · by_contra hn
      have h1 : max m (e S) < e S' := max_lt (not_le.1 hn) (hc.me mS mS' hT.lt)
      have h2 : max m (e S) ∈ Icc (0:ℝ) 1 := ⟨(hc.te mS).1.trans (le_max_right _ _), h1.le.trans (hc.te mS').2⟩
      have h3 : i (max m (e S)) < S' := by have := hc.mi h2 (hc.te mS') h1; rwa [hc.ie S' mS'] at this
      have h4 : S ≤ i (max m (e S)) := by
        have := hc.mi.monotoneOn (hc.te mS) h2 (le_max_right _ _); rwa [hc.ie S mS] at this
      obtain ⟨t, ht, h5, h6⟩ := hT.dense _ S' h4 h3 le_rfl
      have h7 := hc.me (hc.ti h2) (Ioo_subset_Icc_self h5) ht.1
      rw [hc.ei _ h2] at h7
      exact absurd (hm (hout t h5 h6)) (not_le.2 ((le_max_left _ _).trans_lt h7))
  have hd : 0 < e S' - e S := sub_pos.2 (hc.me mS mS' hT.lt)
  unfold Curve.inBlock
  rw [hf, hl]
  refine (N62_7Fin.ofFun_reparam (g := fun s => (pj b).run (e S + (e S' - e S) * s)) (φ := fun u => (e (tm S S' u) - e S) / (e S' - e S))
    ?_ ⟨fun u hu v hv huv => ?_, fun u hu => ?_, fun s hs => ?_⟩ fun u hu => ?_).symm
  · exact ((N59_2Fin.continuous_run _).comp (by fun_prop)).continuousOn
  · refine div_le_div_of_nonneg_right (sub_le_sub_right ?_ _) hd.le
    refine hc.me.monotoneOn (hsub (tm_mem hT.lt hu)) (hsub (tm_mem hT.lt hv)) ?_
    rcases huv.eq_or_lt with rfl | h'
    exacts [le_rfl, (tm_mono hT.lt h').le]
  · have hm := tm_mem hT.lt hu
    have h1 := hc.me.monotoneOn mS (hsub hm) hm.1
    have h2 := hc.me.monotoneOn (hsub hm) mS' hm.2
    exact ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩
  · have h1 : e S + (e S' - e S) * s ∈ Icc (e S) (e S') := tm_mem (sub_pos.1 hd) hs
    have h2 : e S + (e S' - e S) * s ∈ Icc (0:ℝ) 1 := ⟨(hc.te mS).1.trans h1.1, h1.2.trans (hc.te mS').2⟩
    have h3 : i (e S + (e S' - e S) * s) ∈ Icc S S' := by
      have g1 := hc.mi.monotoneOn (hc.te mS) h2 h1.1
      have g2 := hc.mi.monotoneOn h2 (hc.te mS') h1.2
      rw [hc.ie S mS] at g1; rw [hc.ie S' mS'] at g2; exact ⟨g1, g2⟩
    obtain ⟨u, hu, hu'⟩ := tm_surj hT.lt h3
    refine ⟨u, hu, ?_⟩
    show (e (tm S S' u) - e S) / (e S' - e S) = s
    rw [hu', hc.ei _ h2, add_sub_cancel_left, mul_div_cancel_left₀ _ hd.ne']
  · show (pj b).run (e S + (e S' - e S) * ((e (tm S S' u) - e S) / (e S' - e S))) = _
    rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]
    exact hc.run _ (hsub (tm_mem hT.lt hu))

/-- The projected chart is injective over the open half-plane. -/
theorem prc_inj (hS : Sec a c) (hi : l.incident a c) : ∀ w ∈ half, ∀ z ∈ closure half, prc l z = prc l w → z = w := by
  obtain ⟨hl, τ, σ, W⟩ := exists_walls hS.str.la hS.str.lc hi.1 hi.2.2
  have off : ∀ q ∈ a.packedLine.trace, ∀ y ∈ points l.dom, expPacked q ≠ proj y := fun q hq y hy e => by
    obtain ⟨s, hs, rfl⟩ := N29_5Fin.packed_point hS.str.la hq
    obtain ⟨f, i, hc⟩ := exists_clk hS.str.la
    rcases Icc_cases hs with rfl | rfl | h'
    · rw [← hc.run 0 hs, hc.e0, hc.run_zero] at e
      exact Complex.exp_ne_zero y (OnePoint.coe_injective e).symm
    · rw [← hc.run 1 hs, hc.e1, hc.run_one] at e
      exact OnePoint.coe_ne_infty _ e.symm
    · rw [← hc.run s hs, hc.run_mid h'] at e
      exact (hS.proj_off (inc_sub hi hy)).1 ⟨_, ⟨_, rfl⟩, e⟩
  rintro _ ⟨w, hw, rfl⟩ z hz e
  have hw' : w ∈ H := hw
  rw [prc_mid hl (H_sub hw')] at e
  have hd := hl.maps hw'
  induction z using OnePoint.rec with
  | infty => exact absurd e (off _ hi.2.2.1.2.1 _ hd)
  | coe z =>
    by_cases hz0 : z = 0
    · rw [hz0] at e; exact absurd e (off _ hi.2.2.1.1 _ hd)
    · have hz' : z ∈ closure H \ {0} := ⟨mem_clH.2 (N1_1.mem_closure_half hz), hz0⟩
      have e' : proj (l.liftMap z) = proj (l.liftMap w) := (prc_mid hl hz').symm.trans e
      have ho := hS.proj_off (inc_sub hi hd)
      rcases N29_7Fin.real_cases hz' with hH | ⟨y, rfl, hy | hy⟩
      · have h1 := (hS.injGap.mono hS.sub1) (inc_sub hi (hl.maps hH)) (inc_sub hi hd) e'
        exact congrArg pt (hl.inj hz' (H_sub hw') h1)
      · exact absurd ⟨_, ⟨_, (W.right y hy).symm⟩, e'⟩ ho.1
      · exact absurd ⟨_, ⟨_, (W.left y hy).symm⟩, e'⟩ ho.2

/-- The projected chart has countable fibres. -/
theorem prc_fib (hS : Str a c) (hi : l.incident a c) (q : Sph) : {z ∈ closure half | prc l z = q}.Countable := by
  obtain ⟨hl, -⟩ := exists_walls hS.la hS.lc hi.1 hi.2.2
  have h1 : {w : ℂ | proj w = q}.Countable := by
    rcases eq_empty_or_nonempty {w : ℂ | proj w = q} with h | ⟨w₀, h0⟩
    · rw [h]; exact countable_empty
    · refine (countable_range fun n : ℤ => deck n w₀).mono fun w hw => ?_
      obtain ⟨n, e⟩ := deck_exp (hw.trans h0.symm : proj w = proj w₀)
      exact ⟨n, e.symm⟩
  have h2 : {z ∈ closure H \ {0} | proj (l.liftMap z) = q}.Countable :=
    MapsTo.countable_of_injOn (f := l.liftMap) (fun z hz => hz.2) (hl.inj.mono fun z hz => hz.1) h1
  refine ((h2.image pt).union (countable_singleton pole |>.insert (pt 0))).mono ?_
  rintro z ⟨hz, e⟩
  induction z using OnePoint.rec with
  | infty => exact .inr (.inr rfl)
  | coe z =>
    by_cases hz0 : z = 0
    · exact .inr (.inl (by rw [hz0]; rfl))
    · have hz' : z ∈ closure H \ {0} := ⟨mem_clH.2 (N1_1.mem_closure_half hz), hz0⟩
      exact .inl ⟨z, ⟨hz', (prc_mid hl hz').symm.trans e⟩, rfl⟩

/-- **The traversal of a lens by the second line** is the only crossing. -/
theorem traversal_spec (h : Core a.pos b.pos) (hi : l.incident a (a.translate 1)) :
    IsChord half (pt 0) pole (l.traversal b.packedLine) ∧
      (l.traversal b.packedLine).map (prc l) = (pj b).inBlock (proj '' points l.dom) ∧
      ∀ c : Curve, c.trace ⊆ closure half → c.map (prc l) = (pj b).inBlock (proj '' points l.dom) → c = l.traversal b.packedLine := by
  have hS := sec_next h
  obtain ⟨S, S', hT⟩ := exists_tms h hi
  obtain ⟨hl, -⟩ := exists_walls hS.str.la hS.str.lc hi.1 hi.2.2
  have mS : S ∈ Icc (0:ℝ) 1 := ⟨hT.h0, hT.lt.le.trans hT.h1⟩
  have mS' : S' ∈ Icc (0:ℝ) 1 := ⟨hT.h0.trans hT.lt.le, hT.h1⟩
  have hsub : Icc S S' ⊆ Icc 0 1 := Icc_subset_Icc hT.h0 hT.h1
  have hbij := hi.1.2.2.2.1
  have hinv := N29_8Prop.continuousOn_inverse hi.1
  have hg : ContinuousOn (InverseOn l.chart (closure half)) ((fun t => pt (lineArc b.pos t)) '' Icc S S') :=
    hinv.mono (by rintro _ ⟨t, ht, rfl⟩; exact hT.mem t ht)
  obtain ⟨φ, hφ⟩ := N29_5Fin.packed_par h.lg
  set F : ℝ → Sph := fun u => InverseOn l.chart (closure half) (pt (lineArc b.pos (tm S S' u))) with hF
  have eX : l.traversal b.packedLine = Curve.ofFun F := by
    unfold Lens.traversal
    rw [hT.en, hT.ex, N29_8Prop.par_between_map hφ mS mS' hT.lt hg]; rfl
  have hv : ∀ u ∈ Icc (0:ℝ) 1, F u ∈ closure half ∧ l.chart (F u) = pt (lineArc b.pos (tm S S' u)) := fun u hu =>
    Classical.epsilon_spec (p := fun x => x ∈ closure half ∧ l.chart x = pt (lineArc b.pos (tm S S' u)))
      (hbij.surjOn (hT.mem _ (tm_mem hT.lt hu)))
  have hFc : ContinuousOn F (Icc 0 1) := by
    refine hinv.comp ?_ fun u hu => hT.mem _ (tm_mem hT.lt hu)
    refine (arc_cont h.lg).comp (by unfold tm; fun_prop) fun u hu => hsub (tm_mem hT.lt hu)
  have hFi : InjOn F (Icc 0 1) := fun u hu v hv' e => by
    have e1 := (hv u hu).2.symm.trans ((congrArg l.chart e).trans (hv v hv').2)
    have e2 := N29_5Fin.lineArc_injOn h.lg (hsub (tm_mem hT.lt hu)) (hsub (tm_mem hT.lt hv')) (OnePoint.coe_injective e1)
    rcases lt_trichotomy u v with h' | h' | h'
    · exact absurd e2 (tm_mono hT.lt h').ne
    · exact h'
    · exact absurd e2 (tm_mono hT.lt h').ne'
  have hd : ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ 1 → ∃ s ∈ Ioo x y, F s ∈ half := fun x y hx hxy hy => by
    obtain ⟨t, ht, h1, h2⟩ := hT.dense (tm S S' x) (tm S S' y) (tm_mem hT.lt ⟨hx, hxy.le.trans hy⟩).1 (tm_mono hT.lt hxy)
      (tm_mem hT.lt ⟨hx.trans hxy.le, hy⟩).2
    obtain ⟨u, hu, rfl⟩ := tm_surj hT.lt (hT.only t h1 h2)
    refine ⟨u, ⟨?_, ?_⟩, ?_⟩
    · by_contra hn
      rcases (not_lt.1 hn).eq_or_lt with e | e
      · rw [e] at ht; exact lt_irrefl _ ht.1
      · exact absurd ht.1 (tm_mono hT.lt e).le.not_gt
    · by_contra hn
      rcases (not_lt.1 hn).eq_or_lt with e | e
      · rw [← e] at ht; exact lt_irrefl _ ht.2
      · exact absurd ht.2 (tm_mono hT.lt e).le.not_gt
    · obtain ⟨w, hw, e⟩ := hl.surj h2
      have e1 : l.chart (F u) = l.chart (pt w) := by
        rw [(hv u hu).2, hl.chart w (H_sub hw), e, lineArc_mid h1]
      rw [hbij.injOn (hv u hu).1 (cl_half (subset_closure hw)) e1]
      exact half_mem hw
  have hP := prc_cont hS.str hi
  have hblock : (pj b).inBlock (proj '' points l.dom) = Curve.ofFun fun u => prc l (F u) := by
    rw [block_eq h hi hT]
    refine N5_2.ofFun_congr fun u hu => ?_
    show _ = expPacked (l.chart (F u))
    rw [(hv u hu).2]
  obtain ⟨χ, hχ⟩ := N62_7Fin.exists_clocked hFc
  rw [eX, hblock]
  refine ⟨⟨?_, ?_, ?_⟩, N62_7Fin.map_ofFun hFc (hP.comp hFc fun u hu => (hv u hu).1), fun c hc e => ?_⟩
  · rw [hχ.start]
    refine hbij.injOn (hv 0 ⟨le_rfl, zero_le_one⟩).1 (N4_5.pt_mem_closure_half (by simp)) ?_
    rw [(hv 0 ⟨le_rfl, zero_le_one⟩).2]
    show _ = l.entry
    rw [hT.en]; simp [tm]
  · rw [hχ.finish]
    refine hbij.injOn (hv 1 ⟨zero_le_one, le_rfl⟩).1 N4_5.pole_mem_closure_half ?_
    rw [(hv 1 ⟨zero_le_one, le_rfl⟩).2]
    show _ = l.exit
    rw [hT.ex]; simp [tm]
  · rw [hχ.trace]; rintro _ ⟨u, hu, rfl⟩; exact (hv u hu).1
  · exact curve_unique hP (prc_fib hS.str hi) subset_closure (prc_inj hS hi) hFc hFi (fun u hu => (hv u hu).1) hd hc e

end MoT.S16C2
