import IGBlueprint.Lib.N11_4SrbRoot
import IGBlueprint.Lib.N11_4TfaClk
import IGBlueprint.Lib.N11_4SsaPos

/-! # Node 11.4, the middle of a walk, `OrderStepBox`: the times of the middle near the first end

`X`: the middle from the first end on, in the coordinates of the shields. `mid_times`: `arcX` is `X` on `[σ, β]`, from the last visit of `v` to the first point at the
level `-20L`; before it lies in `N`, after it in `C`, between it follows a member of the compact family of the label. -/

set_option autoImplicit false
open Set Filter Topology
open scoped Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Srf
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Sde
open IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Srb
open IGBlueprint.Lib.N11_4Sqg (Sound offs arcX)
open IGBlueprint.Lib.N11_4Sdj (oth dir dir_cont dir_inj dir_ends meets' zcont zinj mem_I)
open IGBlueprint.Lib.N12_2Fin (tip near_iff level_iff near_anti level_near)

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {x : Curve} {N C : Set Sph}

theorem seg_simple {F : ℝ → Sph} (hF : ContinuousOn F I) (iF : InjOn F I) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (h : a < b) : (seg F a b).Simple := by
  refine N11_3Fin.simple_ofFun (seg_cont hF ha hb) fun u hu v hv e => ?_
  exact mul_left_cancel₀ (sub_ne_zero.2 h.ne') (add_left_cancel (iF (mid_mem ha hb hu) (mid_mem ha hb hv) e))

/-- The middle from the first end, in the coordinates of the shields. -/
def X (Φ : Strand A) (x : Curve) (r : ℝ) : Sph := zm Φ.a (Φ.h Φ.a) (dir true Φ.a x.run r)

theorem X_cont (Φ : Strand A) (x : Curve) : ContinuousOn (X Φ x) I := zcont _ _ (dir_cont (N11_3Fin.run_cont x))
theorem X_inj (Φ : Strand A) {x : Curve} (hs : x.Simple) : InjOn (X Φ x) I := zinj _ _ (dir_inj hs)

theorem tip_off (e : End) : tip e ∉ half := by
  cases e
  · exact N11_4Rtw.zero_off
  · exact N11_4Rtw.pole_off

theorem not_level' {e : End} {d : ℝ} {q : Sph} (h : q ∈ extendedLevel e d) : q ∉ e.near d := fun k => N11_4Srb.not_level k h

/-- What is used of the two fixed sets, at a boxed end. -/
structure Got (J : Junction) (s : Side) (N C : Set Sph) : Prop where
  disj : Disjoint N C
  far : closure half \ J.e.near (-(6 * J.L)) ⊆ C
  mid : ∀ x, Uses (J.A.mid J.i) J.e x → (movedTo J.e (offs J) ((J.A.mid J.i).B.toV (J.e.outward x))).trace ⊆ N
  front : ∀ c : Curve, c.trace ⊆ closure half → (J.edge J.h s).front c → ((J.edge J.h s).box.toV c).trace ⊆ N
  box : N11_4Sqg.inner (J.edge J.h s) ⊆ C
  cen : ∀ c ∈ J.edgeK J.h s, c.start ∈ (J.edge J.h s).box.v → ∀ r₀ ∈ I, ∀ t ∈ Icc r₀ 1, c.run r₀ ∈ N11_4Sqg.inner (J.edge J.h s) →
    c.run t ∉ J.e.near (-(20 * J.L)) → (∀ r ∈ Icc 0 t, c.run r ∈ closure half) → (∀ r ∈ Icc r₀ t, c.run r ∉ N11_4Sqg.outer (J.edge J.h s)) →
    c.run '' Icc r₀ t ⊆ C

structure MidT (Φ : Strand A) (x : Curve) (N C : Set Sph) (σ β : ℝ) : Prop where
  pos : 0 < σ
  lt : σ < β
  hi : β < 1
  arc : ∀ κ : Key × Key, κ.1.1 Φ.s.opp = Φ.J₀.nearArc (Φ.J₀.deep Φ.D₀) x → arcX Φ κ = seg (X Φ x) σ β
  inN : ∀ r ∈ Icc 0 σ, X Φ x r ∈ N
  inC : ∀ r ∈ Icc β 1, X Φ x r ∈ C
  at_ : X Φ x β ∈ extendedLevel Φ.a (-(20 * Φ.L))
  near : ∀ r ∈ Ico 0 β, X Φ x r ∈ Φ.a.near (-(20 * Φ.L))
  fam : ∃ y ∈ Φ.J₀.midK Φ.J₀.i, ∀ r ∈ Icc σ β, X Φ x r ∈ (movedTo Φ.J₀.e (offs Φ.J₀) y).trace

theorem mid_times (S : Sound Φ) (H : Got Φ.J₀ Φ.s N C) (hx : x ∈ Φ.mids false) : ∃ σ β, MidT Φ x N C σ β := by
  have L0 := pos_of S
  have hs := hx.1.2.1
  have hh := hx.1.1
  have va := (val_of S Φ.a).1 (Φ.C.i Φ.a)
  have hf := hx.2 Φ.a
  set o := offs Φ.J₀ with ho
  have o1 : -Φ.L ≤ o := offs_ge S
  have o2 : o ≤ 0 := by
    have h1 : ((Φ.J₀.a : ℕ) : ℝ) ≤ ((max Φ.J₀.a Φ.J₀.b : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
    rw [ho]; unfold offs; rw [S.b₀.len]; nlinarith
  have ed : Φ.J₀.deep Φ.D₀ = Φ.h Φ.a := S.ok.tied₀.deep.symm
  have eh : Φ.C.height Φ.L Φ.D false Φ.a = Φ.h Φ.a + o := by rw [← deep_offs S, ed]
  rw [eh] at hf
  have lab : Φ.C.label false Φ.a = Φ.J₀.A.mid Φ.J₀.i := S.ok.tied₀.label
  change (Φ.C.label false Φ.a).fits Φ.a (Φ.h Φ.a + o) false x at hf
  change ArcLabel.valid (Φ.C.label false Φ.a) Φ.a Φ.L _ _ at va
  rw [lab] at hf va
  set B := (Φ.J₀.A.mid Φ.J₀.i).B with hB
  set e := Φ.a with he
  set h := Φ.h Φ.a with hh'
  set F := dir true e x.run with hF
  have Fc : ContinuousOn F I := dir_cont (N11_3Fin.run_cont x)
  have Fe : F 0 = tip e ∧ ∀ d, F 1 ∉ e.near d := dir_ends (i := true) (N11_3Fin.run_cont x) (seg_run x) hh
  have Fh : ∀ u ∈ I, F u ∈ closure half := fun u hu => by
    refine hh.2.2 ?_
    show dir true e x.run u ∈ _
    unfold dir; split_ifs
    exacts [⟨u, hu, rfl⟩, ⟨1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, rfl⟩]
  have Xc : ContinuousOn (X Φ x) I := X_cont Φ x
  have X0 : X Φ x 0 = tip e := by show zm e h (F 0) = _; rw [Fe.1]; exact N11_4Ssa.zm_tip e e h
  have nr : ∀ (d : ℝ) (u : ℝ), X Φ x u ∈ e.near d ↔ F u ∈ e.near (h + d) := fun d u => zoom_mem_near e h d _
  obtain ⟨σ, T, h1, h2, h3, h4, h5, h6, h7⟩ := use_times va L0 hs hh hf
  have low : ∀ u ∈ Icc 0 T, X Φ x u ∈ e.near (-(20 * Φ.L)) := fun u hu =>
    (nr _ _).2 (near_anti (by linarith) ((zoom_mem_near e (h + o) (-Φ.L) _).1 (h7 u hu)))
  have hσ : σ ∈ I := mem_I I0 h2 h1
  -- the first point at the level
  have key := from_key (t := o) (η := 1) (e := e) (d := h) va.1 Fc Fe.1 h1 h2 h3 h4 h5 h6 low ⟨hσ.2, le_rfl⟩ (fun k => Fe.2 _ ((nr _ 1).1 k))
  obtain ⟨w, hw, w1, w2, w3⟩ := seg_through Xc hσ I1 (N11_4Sdj.level_closed e (-(20 * Φ.L)))
  rw [show zoomEnd e h (seg F σ 1) = seg (X Φ x) σ 1 from N11_4Sdj.zseg e h Fc hσ I1, w3] at key
  set β := σ + (1 - σ) * w with hβ
  obtain ⟨v, hv, hvl⟩ := meets' (d := -(20 * Φ.L)) Xc X0 I1 (fun k => Fe.2 _ ((nr _ 1).1 k))
  have hv1 : v < 1 := lt_of_le_of_ne hv.2 fun k => by
    have := level_near (e := e) (show -(21 * Φ.L) < -(20 * Φ.L) by linarith) hvl
    rw [k] at this; exact Fe.2 _ ((nr _ 1).1 this)
  have hvT : T < v := by
    by_contra k
    exact not_level' hvl (low v ⟨hv.1, not_lt.1 k⟩)
  have σv : σ < v := h1.2.trans_lt hvT
  have σ1 : 0 < 1 - σ := by linarith
  have wv : w ≤ (v - σ) / (1 - σ) := by
    by_contra k
    refine w1 ((v - σ) / (1 - σ)) ⟨div_nonneg (by linarith) σ1.le, (div_le_one σ1).2 (by linarith)⟩ (not_le.1 k) ?_
    rwa [mul_div_cancel₀ _ σ1.ne', add_sub_cancel]
  have βv : β ≤ v := by
    have := mul_le_mul_of_nonneg_left wv σ1.le
    rw [mul_div_cancel₀ _ σ1.ne'] at this; linarith
  have w1' : w < 1 := lt_of_le_of_lt wv ((div_lt_one σ1).2 (by linarith))
  have atβ := w2 w1'
  have before : ∀ r ∈ Ico 0 β, X Φ x r ∉ extendedLevel e (-(20 * Φ.L)) := fun r hr k => by
    rcases le_or_gt r σ with q | q
    · exact not_level' k (low r ⟨hr.1, q.trans h1.2⟩)
    · refine w1 ((r - σ) / (1 - σ)) ⟨div_nonneg (by linarith) σ1.le, (div_le_one σ1).2 (by linarith [hr.2, βv])⟩ ?_ ?_
      · rw [div_lt_iff₀ σ1]; have := hr.2; rw [hβ] at this; linarith
      · rwa [mul_div_cancel₀ _ σ1.ne', add_sub_cancel]
  have σβ : σ < β := by
    refine lt_of_le_of_ne (by rw [hβ]; nlinarith [hw.1]) fun k => ?_
    exact not_level' atβ (k ▸ low σ h1)
  have βI : β ∈ I := ⟨hσ.1.trans σβ.le, βv.trans hv1.le⟩
  have nearβ : ∀ r ∈ Ico 0 β, X Φ x r ∈ e.near (-(20 * Φ.L)) := fun r hr => by
    by_contra k
    obtain ⟨v', hv', q⟩ := meets' Xc X0 ⟨hr.1, hr.2.le.trans βI.2⟩ k
    exact before v' ⟨hv'.1, hv'.2.trans_lt hr.2⟩ q
  -- the middle in the coordinates of its label
  set G : ℝ → Sph := fun u => zm e (h + o) (F u) with hG
  have Gc : ContinuousOn G I := zcont _ _ Fc
  have Gi : InjOn G I := zinj _ _ (dir_inj hs)
  have GX : ∀ u, dilation (Real.exp (e.sign * o)) (G u) = X Φ x u := fun u => by
    show _ = zm e h (F u)
    have := zm_add e (h + o) (-o) (F u)
    rw [show h + o + -o = h by ring] at this
    rw [← this]; show dilation _ _ = dilation _ _; rw [mul_neg, neg_neg]
  set y := zoomEnd e (h + o) x with hy
  have ey : e.outward y = seg G 0 1 := N11_4Sdj.out_zoom Fc (out_run e x)
  have uy : Uses (Φ.J₀.A.mid Φ.J₀.i) Φ.J₀.e y := by
    rw [S.b₀.at_]
    exact ⟨N6_5.halfChord_map_dilation hh (Real.exp_pos _), N11_4ProtectedStroke.simple_zoom e _ hs, hf⟩
  have ps : B.passes (seg G 0 1) := ey ▸ hf.1
  obtain ⟨s, T', a1, a2, a3, a4, a5, a6, a7⟩ := passes_times va.1 Gc ps
  have sI : s ∈ I := mem_I I0 a2 a1
  have es : s = σ := by
    rcases lt_trichotomy s σ with k | k | k
    exacts [absurd h3 (a6 σ hσ k), k, absurd a3 (h6 s sI k)]
  rw [es] at a7
  refine ⟨σ, β, ?_, σβ, βv.trans_lt hv1, fun κ hκ => ?_, fun r hr => ?_, fun r hr => ?_, atβ, nearβ, ?_⟩
  · refine lt_of_le_of_ne hσ.1 fun k => ?_
    have h8 : zm e (h + o) (F 0) ∈ half := by
      have := va.1.2.2; exact this (image_mono (fun _ q => q.1) (k ▸ h3))
    rw [Fe.1, N11_4Ssa.zm_tip] at h8
    exact tip_off e h8
  · unfold arcX
    rw [hκ, moved_eq, moved_eq, neg_neg, near_eq S, ed]
    rw [N11_4Sdj.zoom_outward, out_run e x]
    exact key
  · refine H.mid y uy ?_
    rw [S.b₀.at_, ey, a7]
    have : (movedTo e o (seg G 0 σ)).trace = dilation (Real.exp (e.sign * o)) '' (seg G 0 σ).trace :=
      N62_6Fin.trace_map' (N17_2Rev.continuous_dilation (Real.exp_pos _)).continuousOn
    rw [this]
    exact ⟨G r, (seg_mem Gc I0 hσ hσ.1).2 ⟨r, hr, rfl⟩, GX r⟩
  all_goals
    obtain ⟨t, ht, k1, k2, k3⟩ := S.b₀.ok.central.midArc _ y uy
    have ec : centralPart (Φ.J₀.A.mid Φ.J₀.i) Φ.J₀.e y = seg G σ 1 := by
      rw [S.b₀.at_]; unfold centralPart EndBox.fromV
      rw [ey, a7, rest_up Gc I0 I1 hσ]
    rw [ec] at k1 k2 k3
    rw [S.b₀.at_, S.b₀.len] at k2 k3
    obtain ⟨θ, t1, t2, t3, t4, t5, t6⟩ := N11_4Tfa.run_seg Gc Gi hσ.1 (σv.trans hv1) le_rfl
    have conv : ∀ {d u}, G u ∈ e.near d ↔ X Φ x u ∈ e.near (o + d) := fun {d u} => by
      rw [nr, ← add_assoc]; exact zoom_mem_near e (h + o) d _
    have βt : β ≤ θ t := by
      by_contra k
      refine k2 ?_
      rw [t6 t ht, conv]
      exact near_anti (by linarith) (nearβ _ ⟨hσ.1.trans (t2 ht).1, not_le.1 k⟩)
    have γc := N11_3Fin.run_cont (seg G σ 1)
  · -- after the level
    have rI : r ∈ I := ⟨βI.1.trans hr.1, hr.2⟩
    have Xh : X Φ x r ∈ closure half := N6_5.dilation_mapsTo_closure_half (Real.exp_pos _) (Fh r rI)
    refine H.far ⟨Xh, ?_⟩
    rw [S.b₀.at_, S.b₀.len]
    intro q
    have q' : G r ∈ e.near (-(6 * Φ.L)) := conv.2 (near_anti (by linarith) q)
    obtain ⟨u, hu, eu⟩ := t3 ⟨σβ.le.trans hr.1, hr.2⟩
    rcases le_or_gt t u with k | k
    · refine k3 u ⟨k, hu.2⟩ ?_
      rw [t6 u hu, eu]; exact near_anti (by linarith) q'
    · -- on the member of the family: it has been beyond `-8L`
      obtain ⟨-, -, -, -, st, -⟩ := (S.b₀.ok.central.midCompact Φ.J₀.i).2 _ k1
      have t0 : 0 < t := hu.1.trans_lt k
      obtain ⟨β', hβ', eβ'⟩ := t3 (show β ∈ Icc σ 1 from ⟨σβ.le, βI.2⟩)
      have hle : β' ≤ u := by
        by_contra q1
        have := t1 hu hβ' (not_le.1 q1)
        rw [eu, eβ'] at this; exact absurd hr.1 (not_le.2 this)
      obtain ⟨ψ, p1, p2, p3, -, -, p6⟩ := N11_4Tfa.run_seg γc (show InjOn (seg G σ 1).run I from seg_simple Gc Gi hσ I1 (σv.trans hv1)) le_rfl t0 ht.2
      rw [← N11_4Ssn.part_run] at p6
      obtain ⟨a, ha, ea⟩ := p3 (show β' ∈ Icc 0 t from ⟨hβ'.1, hle.trans k.le⟩)
      obtain ⟨b, hb, eb⟩ := p3 (show u ∈ Icc 0 t from ⟨hu.1, k.le⟩)
      have hab : a ≤ b := by
        by_contra q1
        have := p1 hb ha (not_le.1 q1)
        rw [ea, eb] at this; exact absurd hle (not_le.2 this)
      have := st.2 a ha b hb hab
      rw [p6 a ha, p6 b hb, ea, eb, t6 _ hβ', t6 _ hu, eu, eβ', S.b₀.at_, S.b₀.len] at this
      refine this (fun q1 => ?_) q'
      rw [conv] at q1
      exact not_level' atβ (near_anti (by linarith) q1)
  · refine ⟨_, k1, fun r hr => ?_⟩
    obtain ⟨u, hu, eu⟩ := t3 (show r ∈ Icc σ 1 from ⟨hr.1, hr.2.trans βI.2⟩)
    have hut : u ≤ t := by
      by_contra q1
      have := t1 ht hu (not_le.1 q1)
      rw [eu] at this; exact absurd (βt.trans_lt this) (not_lt.2 hr.2)
    have hm : (movedTo Φ.J₀.e o ((seg G σ 1).part 0 t)).trace = dilation (Real.exp (e.sign * o)) '' ((seg G σ 1).part 0 t).trace := by
      rw [S.b₀.at_]; exact N62_6Fin.trace_map' (N17_2Rev.continuous_dilation (Real.exp_pos _)).continuousOn
    rw [hm]
    refine ⟨G r, ?_, GX r⟩
    rw [N11_4Ssn.part_run]
    exact (seg_mem γc I0 ht ht.1).2 ⟨u, ⟨hu.1, hut⟩, by rw [t6 u hu, eu]⟩

end IGBlueprint.Lib.N11_4Srf
