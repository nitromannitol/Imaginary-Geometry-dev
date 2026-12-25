import IGBlueprint.Lib.PrintedP11SingularDefs
import IGBlueprint.Lib.N29_8PropDet

/-!
# Contacts of lines which agree up to a time

`Cmp a a' c T` says that the lines `a` and `a' + c` agree up to the time `T`. Crossings and signed
meetings are local, so they pass from the pair `a, d` to the pair `a', d'` at times before `T`
(`facts_at`). The flattening is moved by the translation (`shF`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.PrintedP11
open IGBlueprint IGBlueprint.PrintedIV
open IGBlueprint.Lib.N29_8Prop (Cmp)

/-- The flattening after the translation by `c`. -/
def shF (f : Flattening) (c : ℂ) : Flattening :=
  ⟨(Homeomorph.addRight c).trans f.F, fun z w => f.L (z + c) (w + c)⟩

theorem shF_pairLift {f : Flattening} (h : PairLift univ f.F f.L) (c : ℂ) :
    PairLift univ (shF f c).F (shF f c).L := by
  refine ⟨?_, fun z _ w _ hzw => ?_⟩
  · have hg : Continuous fun x : ℂ × ℂ => (x.1 + c, x.2 + c) := by fun_prop
    exact h.1.comp hg.continuousOn fun x hx =>
      ⟨mem_univ _, mem_univ _, fun e => hx.2.2 (add_right_cancel e)⟩
  · have h1 := h.2 (z + c) (mem_univ _) (w + c) (mem_univ _) fun e => hzw (add_right_cancel e)
    rw [add_sub_add_right_eq_sub] at h1
    exact h1

variable {a a' d d' : Passage} {c : ℂ} {T T' s t u k x : ℝ} {e : Side}

theorem cmp_F (h : Cmp a a' c T) (f : Flattening) (hu : u ≤ T) :
    (shF f c).F (a'.pos u) = f.F (a.pos u) := by
  show f.F (a'.pos u + c) = _
  rw [h.pos u hu, sub_add_cancel]

theorem cmp_L (h : Cmp a a' c T) (f : Flattening) (hs : s ≤ T) (hu : u ≤ T) :
    (shF f c).L (a'.pos s) (a'.pos u) = f.L (a.pos s) (a.pos u) := by
  show f.L (a'.pos s + c) (a'.pos u + c) = _
  rw [h.pos s hs, h.pos u hu, sub_add_cancel, sub_add_cancel]

theorem cmp_height (h : Cmp a a' c T) (f : Flattening) (e : Side) (hu : u ≤ T) :
    (shF f c).height e a' u = f.height e a u := by
  unfold Flattening.height
  rw [cmp_F h f hu]

theorem cmp_localArc (h : Cmp a a' c T) (hs : s < T) (H : a.localArc s) : a'.localArc s := by
  obtain ⟨r, hr, -, hc, hi, hl⟩ := H
  obtain ⟨q, hq, hqr, hqT⟩ : ∃ q, 0 < q ∧ q ≤ r ∧ q ≤ T - s :=
    ⟨_, lt_min hr (sub_pos.2 hs), min_le_left _ _, min_le_right _ _⟩
  have hT : ∀ v ∈ Icc (s - q) (s + q), v ≤ T := fun v hv => by linarith [hv.2]
  have hsub : Icc (s - q) (s + q) ⊆ Icc (s - r) (s + r) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hsec : secantDomain (Icc (s - q) (s + q)) ⊆ secantDomain (Icc (s - r) (s + r)) :=
    fun v hv => ⟨hsub hv.1, hsub hv.2.1, hv.2.2⟩
  refine ⟨q, hq, fun v hv => h.dom' v (hT v hv), ?_, ?_, ?_, ?_⟩
  · exact ((hc.mono hsub).sub continuousOn_const).congr fun v hv => h.pos v (hT v hv)
  · intro v hv w hw hvw
    rw [h.pos v (hT v hv), h.pos w (hT w hw)] at hvw
    exact hi (hsub hv) (hsub hw) (sub_left_injective hvw)
  · exact (hl.1.mono hsec).congr fun v hv => h.arg v.1 v.2 hv.2.2 (hT _ hv.2.1)
  · intro v hv
    have h1 := hl.2 v (hsec hv)
    rw [h.arg v.1 v.2 hv.2.2 (hT _ hv.2.1), h.pos _ (hT _ hv.1), h.pos _ (hT _ hv.2.1),
      sub_sub_sub_cancel_right]
    exact h1

theorem cmp_straight (h : Cmp a a' c T) (hs : s < T) {f : Flattening} (H : f.straight a s) :
    (shF f c).straight a' s := by
  obtain ⟨h1, h2, N, hN, h3, h4⟩ := H
  refine ⟨shF_pairLift h1 c, (cmp_F h f hs.le).trans h2, N ∩ Iic T,
    inter_mem hN (Iic_mem_nhds hs), fun v hv w hw hvw => ?_, fun v hv => ?_⟩
  · show ((shF f c).F (a'.pos v)).re < ((shF f c).F (a'.pos w)).re
    rw [cmp_F h f hv.2, cmp_F h f hw.2]
    exact h3 hv.1 hw.1 hvw
  · rw [cmp_F h f hv.2]
    exact h4 v hv.1

theorem ev_left (ht : t < T) : ∀ᶠ v in 𝓝[<] t, v ≤ T := by
  filter_upwards [self_mem_nhdsWithin] with v hv using (mem_Iio.1 hv).le.trans ht.le

theorem ev_right (ht : t < T) : ∀ᶠ v in 𝓝[>] t, v ≤ T := by
  filter_upwards [Ioo_mem_nhdsGT ht] with v hv using hv.2.le

theorem cmp_fromSide (h : Cmp a a' c T) (ht : t < T) {f : Flattening} (H : f.fromSide e a t) :
    (shF f c).fromSide e a' t := by
  refine ⟨?_, (H.2.and_eventually (ev_left ht)).mono fun v hv => ?_⟩
  · filter_upwards [H.1, ev_left ht] with v h1 h2
    rw [cmp_height h f e h2]
    exact h1
  · rw [cmp_height h f e hv.2]
    exact hv.1

theorem cmp_switched (h : Cmp a a' c T) (ht : t < T) {f : Flattening} (H : f.switched e a t) :
    (shF f c).switched e a' t := by
  refine ⟨(H.1.and_eventually (ev_left ht)).mono fun v hv => ?_,
    (H.2.and_eventually (ev_right ht)).mono fun v hv => ?_⟩
  · rw [cmp_height h f e hv.2]
    exact hv.1
  · rw [cmp_height h f e.opp hv.2]
    exact hv.1

theorem cmp_gap (h : Cmp a a' c T) (h' : Cmp d d' c T') (hs : s < T) (ht : t < T')
    (ho : a.offset = a'.offset) (ho' : d.offset = d'.offset) {f : Flattening}
    (H : f.gap e a d k s t x) : (shF f c).gap e a' d' k s t x := by
  obtain ⟨m, n, ⟨h1, h2⟩, h3⟩ := H
  refine ⟨m, n, ⟨?_, ?_⟩, by rw [← ho, ← ho']; exact h3⟩
  · filter_upwards [h1, Ioo_mem_nhdsGT hs] with v hv hv'
    show a'.arg s v + (shF f c).L (a'.pos s) (a'.pos v) = _
    rw [h.arg s v hv'.1 hv'.2.le, cmp_L h f hs.le hv'.2.le]
    exact hv
  · filter_upwards [h2, self_mem_nhdsWithin] with v hv hv'
    have h5 : v ≤ T' := (mem_Iio.1 hv').le.trans ht.le
    show d'.arg v t + (shF f c).L (d'.pos v) (d'.pos t) =
      Flattening.halfArg e (-(shF f c).F (d'.pos v)) + _
    rw [h'.arg v t hv' ht.le, cmp_L h' f h5 ht.le, cmp_F h' f h5]
    exact hv

/-- **The facts at a contact pass between lines which agree up to a later time.** -/
theorem facts_at (h : Cmp a a' c T) (h' : Cmp d d' c T') (hs : s < T) (ht : t < T')
    (ho : a.offset = a'.offset) (ho' : d.offset = d'.offset) (hF : SheetFacts a' d' k)
    (he : a.pos s = d.pos t) :
    (∀ e, ¬ a.crossesAt d s t e) ∧
      (∀ e x, a.signed d k s t e x → x = d.offset - a.offset) := by
  have h0 : a'.pos s = d'.pos t := by rw [h.pos s hs.le, h'.pos t ht.le, he]
  obtain ⟨h1, h2⟩ := hF s (h.dom' s hs.le) t (h'.dom' t ht.le) h0
  constructor
  · rintro e ⟨⟨p1, p2, -⟩, f, f1, f2⟩
    exact h1 e ⟨⟨cmp_localArc h hs p1, cmp_localArc h' ht p2, h0⟩, shF f c,
      cmp_straight h hs f1, cmp_switched h' ht f2⟩
  · rintro e x ⟨⟨p1, p2, -⟩, f, f1, f2, f3⟩
    rw [ho, ho']
    exact h2 e x ⟨⟨cmp_localArc h hs p1, cmp_localArc h' ht p2, h0⟩, shF f c,
      cmp_straight h hs f1, cmp_fromSide h' ht f2, cmp_gap h h' hs ht ho ho' f3⟩

end IGBlueprint.Lib.PrintedP11
