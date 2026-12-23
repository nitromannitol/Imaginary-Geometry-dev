import IGBlueprint.Lib.N14_1FinTrcSrgGlu

/-!
# Surgery and gluing for a general test

The proofs of `N14_1FinTrcSrg.lean` and `N14_1FinTrcSrgGlu.lean` for any boxes `G`, regions `U` of the exterior parts and `V` of the
records, so that they serve the left and the right curves.
* `surg_gen`: a curve passes the test at both ends if and only if it passes at one end and the cut curve at the other one.
* `rcd_gen`: the bound of the record holds up to the other end.
* `glue_gen`: the simple chord with the lower exterior part of `z` and the upper one of `x`.
* `cen_curve`: the picture of a simple chord off the ray of the side `s` is a simple chord off this ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N11_3Fin
open IGBlueprint.Lib.N14_1FinTrcInn (Cross pic tm)

attribute [-instance] curveTopology

local notation "I" => unitInterval
local notation "ot" => N14_1FinTrcInn.oth

variable {n : ℕ} {G : End → EndBox} {U V : End → Region} {b : ℝ}

/-- The numbers of a test: boxes off the high levels, exterior parts low, records free above. -/
structure Lev (n : ℕ) (b : ℝ) (G : End → EndBox) (U V : End → Region) : Prop where
  valid : ∀ e, (G e).valid
  area : ∀ e, ∀ p ∈ (G e).area, ¬ high n p
  lowb : ∀ e, ∀ p ∈ U e, low b p
  low : ∀ e, ∀ p ∈ U e, low n p
  up : ∀ e, ∀ p, high (2 * n - b) p → p ∈ V e

theorem end_two (e e' : End) : e' = e ∨ e' = ot e := by
  cases e <;> cases e' <;> first | exact Or.inl rfl | exact Or.inr rfl

/-- The bound of the record holds up to the other end. -/
theorem rcd_gen (h : Lev n b G U V) {y : Curve} (hc : y.start = pt 0 ∧ y.finish = pole)
    (hy : ∀ e, Pass (G e) (U e) (cen n e y)) (e : End) (hr : ((G e).fromW (cen n e (reading n G y))).trace ⊆ V e) :
    ((G e).fromW ((G e).fromV (cen n e y))).trace ⊆ V e := by
  obtain ⟨S, T, t⟩ := exists_times' h.valid h.area h.low hc hy
  exact record_all h.valid t h.lowb (h.up e) hy e hr

/-- **Surgery.** -/
theorem surg_gen (h : Lev n b G U V) {y : Curve} (hc : y.start = pt 0 ∧ y.finish = pole) (e : End) :
    ((∀ e, Pass (G e) (U e) (cen n e y) ∧ ((G e).fromW (cen n e (reading n G y))).trace ⊆ V e) ↔
      (Pass (G e) (U e) (cen n e y) ∧ ((G e).fromW ((G e).fromV (cen n e y))).trace ⊆ V e) ∧
        Pass (G (ot e)) (U (ot e)) (cen n (ot e) (cut n (G e) e y)) ∧
          ((G (ot e)).fromW ((G (ot e)).fromV (cen n (ot e) (cut n (G e) e y)))).trace ⊆ V (ot e)) ∧
    (Pass (G e) (U e) (cen n e y) → Pass (G (ot e)) (U (ot e)) (cen n (ot e) (cut n (G e) e y)) →
      reading n G y = cut n (G (ot e)) (ot e) (cut n (G e) e y)) := by
  have both : Pass (G e) (U e) (cen n e y) → Pass (G (ot e)) (U (ot e)) (cen n (ot e) (cut n (G e) e y)) →
      ∀ e, Pass (G e) (U e) (cen n e y) := by
    intro h2 h3 e'
    rcases end_two e e' with rfl | rfl
    · exact h2
    · exact pass_of_cut h.valid h.area h.low h2 h3
  refine ⟨⟨fun hy => ?_, fun ⟨h2, h3⟩ => ?_⟩, fun h2 h3 => ?_⟩
  · have hp := fun e => (hy e).1
    obtain ⟨S, T, t⟩ := exists_times' h.valid h.area h.low hc hp
    refine ⟨⟨hp e, rcd_gen h hc hp e (hy e).2⟩, ?_, ?_⟩
    · have h4 := hp (ot e)
      rw [N14_1FinTrcInn.cen_eq] at h4
      rw [cen_cut' (h.valid e) (t.cr e)]
      refine (pass_grow (h.valid _) (pic_ct _ _ _) (t.cr (ot e)) (by linarith [t.ord' e]) (t.mS' e).2 fun r hr hb => ?_).2 h4
      have := far_high (t.cr e) (out_low (h.valid e) (t.cr e) (h.low e) (hp e)) r hr
      rw [show 2 * (n : ℝ) - n = n by ring] at this
      exact h.area _ _ hb this
    · have h6 := rec_mid h.valid t (ot e)
      rw [oth_oth] at h6
      exact ((rec_cut h.valid t e).trans h6.symm).subset.trans (hy (ot e)).2
  · have hp := both h2.1 h3.1
    obtain ⟨S, T, t⟩ := exists_times' h.valid h.area h.low hc hp
    intro e'
    refine ⟨hp e', ?_⟩
    rcases end_two e e' with rfl | rfl
    · refine ((rec_mid h.valid t e').subset.trans ?_).trans h2.2
      rw [rec_all h.valid t e']
      exact image_mono (Icc_subset_Icc_right (t.mS' _).2)
    · have h6 := rec_mid h.valid t (ot e)
      rw [oth_oth] at h6
      exact (h6.trans (rec_cut h.valid t e).symm).subset.trans h3.2
  · obtain ⟨S, T, t⟩ := exists_times' h.valid h.area h.low hc (both h2 h3)
    exact (cut_cut h.valid t e).symm

/-- **Gluing.** -/
theorem glue_gen (h : Lev n b G U V) {x z : Curve} (cx : halfChord x) (cz : halfChord z) (sx : x.Simple) (sz : z.Simple)
    (px : ∀ e, Pass (G e) (U e) (cen n e x)) (pz : ∀ e, Pass (G e) (U e) (cen n e z)) (hr : reading n G x = reading n G z) :
    ∃ y : Curve, halfChord y ∧ y.Simple ∧ (∀ e, Pass (G e) (U e) (cen n e y)) ∧ reading n G y = reading n G x ∧
      (∀ s : Side, Disjoint x.openTrace s.physicalRay → Disjoint z.openTrace s.physicalRay → Disjoint y.openTrace s.physicalRay) ∧
      cut n (G .bottom) .bottom y = cut n (G .bottom) .bottom x ∧ cut n (G .top) .top y = cut n (G .top) .top z := by
  obtain ⟨S, T, t⟩ := exists_times h.valid h.area h.low cx px
  obtain ⟨S', T', t'⟩ := exists_times h.valid h.area h.low cz pz
  set E : End → Curve := fun e => match e with
    | .bottom => (G .bottom).toV (cen n .bottom z)
    | .top => (G .top).toV (cen n .top x) with hE
  have ext : ∀ e, Ext0 (G e) (U e) (cen n e (reading n G x)) (E e) := fun e => by
    cases e
    · rw [hr]; exact own_ext h.valid ⟨cz.1, cz.2.1⟩ sz pz t' .bottom
    · exact own_ext h.valid ⟨cx.1, cx.2.1⟩ sx px t .top
  have pts : ∀ e, ∀ p ∈ (E e).trace, ofP n e p ∈ x.trace ∨ ofP n e p ∈ z.trace := fun e p hp => by
    cases e
    · exact Or.inr (mem_cenP.1 (ext_sub h.valid t' .bottom p hp))
    · exact Or.inl (mem_cenP.1 (ext_sub h.valid t .top p hp))
  have dn := complete0 h.valid h.area h.low cx sx px ext fun e p hp =>
    (pts e p hp).elim (fun h => cx.2.2 h) fun h => cz.2.2 h
  obtain ⟨S₂, T₂, t₂⟩ := exists_times h.valid h.area h.low dn.chord dn.pass
  refine ⟨_, dn.chord, dn.simple, dn.pass, dn.same, fun s h1 h2 => dn.off _ h1 fun e p hp h3 => ?_, ?_, ?_⟩
  · rcases pts e p hp with h4 | h4
    · exact disjoint_left.1 (trace_off cx h1) h4 h3
    · exact disjoint_left.1 (trace_off cz h2) h4 h3
  · rw [split_b h.valid t₂, split_b h.valid t, dn.same, dn.piece .top]
  · rw [split_t h.valid t₂, split_t h.valid t', dn.same, dn.piece .bottom, hr]

/-! ### The pictures -/

/-- The way back from a picture keeps the two rays. -/
theorem ofP_side {n : ℕ} {e : End} (s : Side) {p : Sph} (hp : p ∈ s.physicalRay) : ofP n e p ∈ s.physicalRay := by
  cases s with
  | right => exact ofP_ray hp
  | left =>
    obtain ⟨r, hr, rfl⟩ := hp
    have hr : r < 0 := by have : 0 < Side.left.sign * r := hr; simpa [Side.sign] using this
    have key : ∀ t : ℝ, logPoint ⟨t, Real.pi⟩ = pt ((-Real.exp t : ℝ) : ℂ) := fun t => by
      unfold logPoint
      congr 1
      rw [show (⟨t, Real.pi⟩ : ℂ) = (t : ℂ) + (Real.pi : ℂ) * Complex.I from Complex.ext (by simp) (by simp), Complex.exp_add,
        Complex.exp_pi_mul_I]
      push_cast; ring
    have e1 : pt ((r : ℝ) : ℂ) = logPoint ⟨Real.log (-r), Real.pi⟩ := by
      rw [key, Real.exp_log (by linarith), neg_neg]
    show ofP n e (pt ((r : ℝ) : ℂ)) ∈ _
    rw [e1, ofP_log]
    have e2 : back n e ⟨Real.log (-r), Real.pi⟩ = ⟨(back n e ⟨Real.log (-r), Real.pi⟩).re, Real.pi⟩ :=
      Complex.ext rfl (back_im _ _ _)
    rw [e2, key]
    refine ⟨_, ?_, rfl⟩
    show 0 < Side.left.sign * _
    simpa [Side.sign] using Real.exp_pos _

theorem cen_curve {x : Curve} {s : Side} (hc : halfChord x) (hs : x.Simple) (ho : Disjoint x.openTrace s.physicalRay) (n : ℕ)
    (e : End) : halfChord (cen n e x) ∧ (cen n e x).Simple ∧ Disjoint (cen n e x).openTrace s.physicalRay := by
  have c := (pic_ct n e x).continuousOn (s := I)
  have pe := pic_ends ⟨hc.1, hc.2.1⟩ n e
  have e0 := N14_1FinTrcInn.cen_eq n e x
  refine ⟨⟨?_, ?_, fun p hp => ?_⟩, ?_, disjoint_left.2 fun p hp hp' => ?_⟩
  · rw [e0, (seg_ends c I0 I1).1]; exact pe.1
  · rw [e0, (seg_ends c I0 I1).2]; exact pe.2
  · rw [e0, seg_trace c I0 I1, uIcc_of_le zero_le_one, pic_eq] at hp
    obtain ⟨t, ht, rfl⟩ := hp
    exact toP_closure n e hc _ ⟨_, tm_mem e ht, rfl⟩
  · rw [e0, seg_all]; exact simple_ofFun c (pic_injOn hs n e)
  · exact disjoint_left.1 (trace_off hc ho) (mem_cenP.1 (image_mono Ioo_subset_Icc_self hp)) (ofP_side s hp')

end IGBlueprint.Lib.N14_1FinTrc
