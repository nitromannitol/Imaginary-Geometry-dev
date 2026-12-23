import IGBlueprint.Lib.N14_1FinTrcRfiTst
import IGBlueprint.Lib.N14_1FinTrcFwdDefs

/-!
# The forward comparison: a curve cut at one end or at both ends, read by times

For a curve `x` which passes both boxes at the times `S`, `T` (`Times`): the cut at one end and its two pictures (`cut_b`, `cut_t`,
`cen_cut`, `cen_cut'`), the cuts in any order (`cut_cut`), a cut as a record with one exterior piece (`split_b`, `split_t`).
`pass_grow`: a longer path passes the box if the rest is off the box. `pass_of_cut`: if the curve passes one box, and the cut curve passes the
other one, then the curve passes both. `record_all`: the bound of the record holds up to the other end.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N11_3Fin
open IGBlueprint.Lib.N14_1FinTrcInn (Cross pic tm unc_cen)

attribute [-instance] curveTopology

local notation "I" => unitInterval
local notation "ot" => N14_1FinTrcInn.oth

theorem oth_eq (e : End) : oth e = ot e := by cases e <;> rfl

theorem low_mono {h h' : ℝ} (hh : h ≤ h') {p : Sph} (hp : low h p) : low h' p := by
  rcases point_cases p with rfl | rfl | ⟨ζ, rfl⟩
  · exact Or.inl rfl
  · exact absurd hp (N14_1FinOvl.not_low_pole _)
  · rw [N14_1FinOvl.low_log] at hp ⊢; linarith

theorem high_mono {h h' : ℝ} (hh : h ≤ h') {p : Sph} (hp : high h' p) : high h p := by
  rcases point_cases p with rfl | rfl | ⟨ζ, rfl⟩
  · exact absurd hp (N14_1FinOvl.not_high_zero _)
  · exact Or.inl rfl
  · rw [N14_1FinOvl.high_log] at hp ⊢; linarith

variable {n : ℕ} {E : EndBox} {x : Curve} {s t b : ℝ}

theorem pic_ct (n : ℕ) (e : End) (x : Curve) : Continuous (pic n e x) := by
  rw [pic_eq]; exact picF_cont (N17_2Window.continuous_run x)

/-! ### One cut -/

theorem cut_b (hE : E.valid) (q : Cross E (pic n .bottom x) s t) : cut n E .bottom x = seg x.run s 1 := by
  have is : s ∈ I := ⟨q.S0, q.ST.trans q.T1⟩
  unfold cut
  rw [N14_1FinTrcInn.cen_eq, (q.pieces hE (pic_ct _ _ _).continuousOn le_rfl q.S0 q.T1 le_rfl).2.2.2.2, pic_eq,
    ← cen_seg_b (N17_2Window.continuous_run x) is I1, unc_cen]

theorem cut_t (hE : E.valid) (q : Cross E (pic n .top x) s t) : cut n E .top x = seg x.run 0 (1 - s) := by
  have is : 1 - s ∈ I := ⟨by linarith [q.ST, q.T1], by linarith [q.S0]⟩
  unfold cut
  have h := cen_seg_t (n := n) (N17_2Window.continuous_run x) I0 is
  rw [sub_sub_cancel, sub_zero] at h
  rw [N14_1FinTrcInn.cen_eq, (q.pieces hE (pic_ct _ _ _).continuousOn le_rfl q.S0 q.T1 le_rfl).2.2.2.2, pic_eq, ← h, unc_cen]

/-- The picture of the cut curve at the end of the cut. -/
theorem cen_cut (hE : E.valid) {e : End} (q : Cross E (pic n e x) s t) : cen n e (cut n E e x) = seg (pic n e x) s 1 := by
  have is : s ∈ I := ⟨q.S0, q.ST.trans q.T1⟩
  have is' : 1 - s ∈ I := ⟨by linarith [is.2], by linarith [is.1]⟩
  have c := N17_2Window.continuous_run x
  cases e
  · rw [cut_b hE q, cen_seg_b c is I1, pic_eq]
  · rw [cut_t hE q, cen_seg_t c I0 is', pic_eq, sub_sub_cancel, sub_zero]

/-- The picture of the cut curve at the other end. -/
theorem cen_cut' (hE : E.valid) {e : End} (q : Cross E (pic n e x) s t) :
    cen n (ot e) (cut n E e x) = seg (pic n (ot e) x) 0 (1 - s) := by
  have is : s ∈ I := ⟨q.S0, q.ST.trans q.T1⟩
  have is' : 1 - s ∈ I := ⟨by linarith [is.2], by linarith [is.1]⟩
  have c := N17_2Window.continuous_run x
  cases e
  · show cen n .top _ = seg (pic n .top x) _ _
    rw [cut_b hE q, cen_seg_t c is I1, pic_eq, sub_self]
  · show cen n .bottom _ = seg (pic n .bottom x) _ _
    rw [cut_t hE q, cen_seg_b c I0 is', pic_eq]

/-! ### Both cuts -/

variable {G : End → EndBox} {U V : End → Region} {S T : End → ℝ}

theorem Times.mS (h : Times n G x S T) (e : End) : S e ∈ I := ⟨(h.cr e).S0, (h.cr e).ST.trans (h.cr e).T1⟩
theorem Times.mT (h : Times n G x S T) (e : End) : T e ∈ I := ⟨(h.cr e).S0.trans (h.cr e).ST, (h.cr e).T1⟩
theorem Times.ord' (h : Times n G x S T) (e : End) : T (ot e) + S e ≤ 1 := by have := h.ord (ot e); rwa [oth_oth] at this
theorem Times.mS' (h : Times n G x S T) (e : End) : 1 - S e ∈ I := ⟨by linarith [(h.mS e).2], by linarith [(h.mS e).1]⟩
theorem Times.bt (h : Times n G x S T) : S .bottom ≤ 1 - S .top := by
  have h1 := h.ord .bottom
  simp only [N14_1FinTrcInn.oth] at h1
  linarith [(h.cr .bottom).ST]

theorem Times.read (hG : ∀ e, (G e).valid) (h : Times n G x S T) : reading n G x = seg x.run (S .bottom) (1 - S .top) := by
  conv_lhs => rw [seg_run x]
  exact reading_path hG (N17_2Window.continuous_run x) (fun e => pic_eq n e x ▸ h.cr e) (by
    have := h.ord' .bottom; simp only [N14_1FinTrcInn.oth] at this; linarith)

/-- **The cuts in any order.** -/
theorem cut_cut (hG : ∀ e, (G e).valid) (h : Times n G x S T) (e : End) :
    cut n (G (ot e)) (ot e) (cut n (G e) e x) = reading n G x := by
  cases e
  · rfl
  · have c := N17_2Window.continuous_run x
    have q := h.cr .bottom
    show cut n (G .bottom) .bottom (cut n (G .top) .top x) = _
    rw [cut_t (hG _) (h.cr .top), h.read hG]
    unfold cut
    have o := h.ord .bottom
    simp only [N14_1FinTrcInn.oth] at o
    rw [cen_seg_b c I0 (h.mS' .top), ← pic_eq, (q.pieces (hG _) (pic_ct _ _ _).continuousOn le_rfl q.S0 (by linarith)
      (h.mS' .top).2).2.2.2.2, pic_eq, ← cen_seg_b c (h.mS .bottom) (h.mS' .top), unc_cen]

/-- The cut at the bottom is the record with the upper exterior part. -/
theorem split_b (hG : ∀ e, (G e).valid) (h : Times n G x S T) :
    cut n (G .bottom) .bottom x = (reading n G x).join (unc n .top ((G .top).toV (cen n .top x))) := by
  have q := h.cr .top
  have c := N17_2Window.continuous_run x
  rw [cut_b (hG _) (h.cr .bottom), h.read hG, N14_1FinTrcInn.cen_eq,
    (q.pieces (hG _) (pic_ct _ _ _).continuousOn le_rfl q.S0 q.T1 le_rfl).2.2.1, unc_seg_t (pic_ct _ _ _) I0 (h.mS .top)]
  have e1 : seg (ofP n .top ∘ pic n .top x) (S .top) 0 = seg x.run (1 - S .top) 1 := by
    refine N17_2Chart.ofFun_congr fun u => ?_
    rw [pic_eq]
    show ofP n .top (toP n .top (x.run (1 - _))) = _
    rw [ofP_toP]; congr 1; ring
  rw [e1]
  obtain ⟨u, hu, eu, -⟩ := lin_mem' (a := S .bottom) (b := 1) (s := 1 - S .top) ⟨h.bt, (h.mS' .top).2⟩
  exact (seg_join c.continuousOn (h.mS .bottom) I1 hu eu).symm

/-- The cut at the top is the record with the lower exterior part. -/
theorem split_t (hG : ∀ e, (G e).valid) (h : Times n G x S T) :
    cut n (G .top) .top x = (unc n .bottom ((G .bottom).toV (cen n .bottom x))).join (reading n G x) := by
  have q := h.cr .bottom
  have c := N17_2Window.continuous_run x
  rw [cut_t (hG _) (h.cr .top), h.read hG, N14_1FinTrcInn.cen_eq,
    (q.pieces (hG _) (pic_ct _ _ _).continuousOn le_rfl q.S0 q.T1 le_rfl).2.2.1, unc_seg_b (pic_ct _ _ _) I0 (h.mS .bottom)]
  have e1 : seg (ofP n .bottom ∘ pic n .bottom x) 0 (S .bottom) = seg x.run 0 (S .bottom) := by
    refine N17_2Chart.ofFun_congr fun u => ?_
    rw [pic_eq]
    exact ofP_toP n .bottom _
  rw [e1]
  obtain ⟨u, hu, eu, -⟩ := lin_mem' (a := 0) (b := 1 - S .top) (s := S .bottom) ⟨(h.mS _).1, h.bt⟩
  exact (seg_join c.continuousOn I0 (h.mS' .top) hu eu).symm

/-! ### The passage of a box by times -/

/-- A longer path passes the box if the rest is off the box. -/
theorem pass_grow {f : ℝ → Sph} {W : Region} (hE : E.valid) (hf : Continuous f) (q : Cross E f s t) (hb : t ≤ b) (hb' : b ≤ 1)
    (hr : ∀ r ∈ Icc b 1, f r ∉ E.area) : Pass E W (seg f 0 b) ↔ Pass E W (seg f 0 1) := by
  have it : t ∈ I := ⟨q.S0.trans q.ST, q.T1⟩
  have ib : b ∈ I := ⟨it.1.trans hb, hb'⟩
  have hc := hf.continuousOn (s := I)
  obtain ⟨-, p2, p3, p4, -⟩ := q.pieces hE hc le_rfl q.S0 hb hb'
  obtain ⟨-, r2, r3, r4, -⟩ := q.pieces hE hc le_rfl q.S0 q.T1 le_rfl
  have t3 := seg_trace hc it ib
  have t4 := seg_trace hc it I1
  rw [uIcc_of_le hb] at t3
  rw [uIcc_of_le q.T1] at t4
  have key : ∀ C ⊆ E.area, Disjoint (f '' Icc t b) C ↔ Disjoint (f '' Icc t 1) C := fun C hC => by
    refine ⟨fun h => disjoint_left.2 ?_, fun h => h.mono_left (image_mono (Icc_subset_Icc_right hb'))⟩
    rintro _ ⟨r, hr', rfl⟩ h2
    rcases le_total r b with h3 | h3
    · exact disjoint_left.1 h ⟨r, ⟨hr'.1, h3⟩, rfl⟩ h2
    · exact hr r ⟨h3, hr'.2⟩ (hC h2)
  have k1 := key (E.F '' {z ∈ EndBox.frame | z.re ≤ 3 / 2 ∧ |z.im| ≤ 2}) (image_mono fun _ hz => hz.1)
  have k2 := key E.v (image_mono fun _ hz => hz.1)
  constructor <;> intro h
  · refine h.of_cross (r2.trans p2.symm) (by rw [r3, ← p3]; exact h.ext) (by rw [r3, ← p3]; exact h.out) ?_ ?_
    · rw [r4]; exact ⟨by rw [(seg_ends hc it I1).1]; exact q.w, by rw [t4]; exact k1.1 (t3 ▸ p4 ▸ h.inn.2)⟩
    · rw [r4, t4]; exact k2.1 (t3 ▸ p4 ▸ h.off)
  · refine h.of_cross (p2.trans r2.symm) (by rw [p3, ← r3]; exact h.ext) (by rw [p3, ← r3]; exact h.out) ?_ ?_
    · rw [p4]; exact ⟨by rw [(seg_ends hc it ib).1]; exact q.w, by rw [t3]; exact k1.2 (t4 ▸ r4 ▸ h.inn.2)⟩
    · rw [p4, t3]; exact k2.2 (t4 ▸ r4 ▸ h.off)

/-- The exterior part at one end is high in the picture of the other end. -/
theorem far_high {e : End} {h : ℝ} (_ : Cross E (pic n e x) s t) (hl : ∀ r ∈ Icc 0 s, low h (pic n e x r)) :
    ∀ r ∈ Icc (1 - s) 1, high (2 * n - h) (pic n (ot e) x r) := fun r hr => by
  have h1 := flip_high (n := n) (e := e) (hl (1 - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩)
  rw [pic_eq] at h1 ⊢
  have h2 := picF_oth n e x.run (1 - r)
  rw [sub_sub_cancel] at h2
  rwa [h2]

/-- The low exterior part of a curve which passes a box. -/
theorem out_low {e : End} {h : ℝ} {W : Region} (hE : E.valid) (q : Cross E (pic n e x) s t) (hW : ∀ p ∈ W, low h p)
    (hx : Pass E W (cen n e x)) : ∀ r ∈ Icc 0 s, low h (pic n e x r) := fun r hr => by
  have c := (pic_ct n e x).continuousOn (s := I)
  have is : s ∈ I := ⟨q.S0, q.ST.trans q.T1⟩
  have h := hx.out
  rw [N14_1FinTrcInn.cen_eq, (q.pieces hE c le_rfl q.S0 q.T1 le_rfl).2.2.1, seg_trace c I0 is, uIcc_of_le q.S0] at h
  exact hW _ (h ⟨r, hr, rfl⟩)

/-- **Surgery**: the curve passes one box, the cut curve passes the other one. -/
theorem pass_of_cut (hG : ∀ e, (G e).valid) (hA : ∀ e, ∀ p ∈ (G e).area, ¬ high n p) (hU : ∀ e, ∀ p ∈ U e, low n p) {e : End}
    (h1 : Pass (G e) (U e) (cen n e x)) (h2 : Pass (G (ot e)) (U (ot e)) (cen n (ot e) (cut n (G e) e x))) :
    Pass (G (ot e)) (U (ot e)) (cen n (ot e) x) := by
  have c := pic_ct n (ot e) x
  obtain ⟨s, t, q⟩ := exists_cross (hG e) (pic_ct n e x) (by rw [← N14_1FinTrcInn.cen_eq]; exact h1)
  have hst : s < t := q.ST.lt_of_ne fun h => disjoint_left.1 (vw_disjoint (hG e)) q.v (h ▸ q.w)
  have hs : 0 < 1 - s := by linarith [q.T1]
  rw [cen_cut' (hG e) q] at h2
  have e1 : seg (pic n (ot e) x) 0 (1 - s) = seg (fun r => pic n (ot e) x ((1 - s) * r)) 0 1 :=
    N17_2Chart.ofFun_congr fun u => by congr 1; ring
  obtain ⟨s', t', q'⟩ := exists_cross (hG (ot e)) (F := fun r => pic n (ot e) x ((1 - s) * r)) (c.comp (by fun_prop)) (e1 ▸ h2)
  have dv : ∀ r, (1 - s) * (r / (1 - s)) = r := fun r => by field_simp
  have q2 : Cross (G (ot e)) (pic n (ot e) x) ((1 - s) * s') ((1 - s) * t') := by
    refine ⟨mul_nonneg hs.le q'.S0, mul_le_mul_of_nonneg_left q'.ST hs.le, by nlinarith [q'.T1, q.S0], q'.w, fun r hr => ?_, q'.v,
      fun r hr => ?_⟩
    · have := q'.w_off (r / (1 - s)) ⟨div_nonneg hr.1 hs.le, (div_lt_iff₀ hs).2 (by linarith [hr.2])⟩
      simpa only [dv] using this
    · have := q'.v_off (r / (1 - s)) ⟨(lt_div_iff₀ hs).2 (by linarith [hr.1]), (div_le_iff₀ hs).2 (by linarith [hr.2])⟩
      simpa only [dv] using this
  rw [N14_1FinTrcInn.cen_eq]
  refine (pass_grow (hG _) c q2 (b := 1 - s) (by nlinarith [q'.T1]) (by linarith [q.S0]) fun r hr h => ?_).1 h2
  have := far_high q (out_low (hG e) q (hU e) h1) r hr
  rw [show 2 * (n : ℝ) - n = n by ring] at this
  exact hA _ _ h this

/-! ### The records -/

variable {e : End}

/-- The record after the line `w`, up to the other tip. -/
theorem rec_mid (hG : ∀ e, (G e).valid) (h : Times n G x S T) (e : End) :
    ((G e).fromW (cen n e (reading n G x))).trace = pic n e x '' Icc (T e) (1 - S (ot e)) := by
  have q := h.cr e
  rw [h.record hG e, (q.pieces (hG e) (pic_ct _ _ _).continuousOn q.S0 le_rfl (h.ord e |> fun h => by linarith)
    (h.mS' _).2).2.2.2.1, seg_trace (pic_ct _ _ _).continuousOn (h.mT e) (h.mS' _), uIcc_of_le (by linarith [h.ord e])]

/-- The whole curve after the line `w`. -/
theorem rec_all (hG : ∀ e, (G e).valid) (h : Times n G x S T) (e : End) :
    ((G e).fromW ((G e).fromV (cen n e x))).trace = pic n e x '' Icc (T e) 1 := by
  have q := h.cr e
  have c := (pic_ct n e x).continuousOn (s := I)
  rw [N14_1FinTrcInn.cen_eq, (q.pieces (hG e) c le_rfl q.S0 q.T1 le_rfl).2.2.2.2,
    (q.pieces (hG e) c q.S0 le_rfl q.T1 le_rfl).2.2.2.1, seg_trace c (h.mT e) I1, uIcc_of_le q.T1]

/-- The cut curve after the line `w` of the other box. -/
theorem rec_cut (hG : ∀ e, (G e).valid) (h : Times n G x S T) (e : End) :
    ((G (ot e)).fromW ((G (ot e)).fromV (cen n (ot e) (cut n (G e) e x)))).trace =
      pic n (ot e) x '' Icc (T (ot e)) (1 - S e) := by
  have q := h.cr (ot e)
  have c := (pic_ct n (ot e) x).continuousOn (s := I)
  have o : T (ot e) ≤ 1 - S e := by linarith [h.ord' e]
  rw [cen_cut' (hG e) (h.cr e), (q.pieces (hG _) c le_rfl q.S0 o (h.mS' _).2).2.2.2.2,
    (q.pieces (hG _) c q.S0 le_rfl o (h.mS' _).2).2.2.2.1, seg_trace c (h.mT _) (h.mS' e), uIcc_of_le o]

/-- **The bound of the record holds up to the other end.** -/
theorem record_all (hG : ∀ e, (G e).valid) (h : Times n G x S T) {b : ℝ} (hU : ∀ e, ∀ p ∈ U e, low b p) {W : Region}
    (hW : ∀ p, high (2 * n - b) p → p ∈ W) (hx : ∀ e, Pass (G e) (U e) (cen n e x)) (e : End)
    (hr : ((G e).fromW (cen n e (reading n G x))).trace ⊆ W) : ((G e).fromW ((G e).fromV (cen n e x))).trace ⊆ W := by
  rw [rec_mid hG h] at hr
  rw [rec_all hG h]
  rintro _ ⟨r, hr', rfl⟩
  rcases le_total r (1 - S (ot e)) with h1 | h1
  · exact hr ⟨r, ⟨hr'.1, h1⟩, rfl⟩
  · have := far_high (h.cr (ot e)) (out_low (hG _) (h.cr (ot e)) (hU _) (hx _)) r ⟨h1, hr'.2⟩
    rw [oth_oth] at this
    exact hW _ this

end IGBlueprint.Lib.N14_1FinTrc
