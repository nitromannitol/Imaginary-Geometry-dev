import XCoverRoot

/-!
# Which side each arm of the inner edge reads

`forceRead : ForceRead`. Line 2 does the whole job: it lies between line 1 and its next translate and shares an arc with
neither. The part of the inner edge below the force mark is read in the closure of the lower side of line 2, the part above
it in the closure of the upper side. If the image of a small half disc at the force mark of `J` missed the region between
line 1 and its translate, it would lie on one side of both, and the boundary values would give an arc of line 2 on one
of the two lines.
-/

set_option autoImplicit false

noncomputable section
namespace IGBlueprint.Root79XCover

open IGBlueprint AnnularCut IGBlueprint.QGrow IGBlueprint.Root79Transport IGBlueprint.Root79Line2 IGBlueprint.Root79Tail
open Set Filter Topology Complex Metric IGBlueprint.Lib.N79_1RingEdge IGBlueprint.Lib.N29_1
open scoped Real Classical

/-- The extended line of either line is a proper line. -/
theorem properLine_ext' {I : AnnularCut} {B : Curve} {s : Bool} (hI : I.marked) (simple : B.Simple)
    (start : B.start = I.start s)
    (finish : B.finish ∈ I.oneEdge) (trace : B.trace ⊆ closure I.strip)
    (fin : ∀ t ∈ Icc (0 : ℝ) 1, B.run t = pt (value (B.run t))) : ProperLine (I.extendedLine B).pos := by
  have mI : 0 < I.modulus := hI.2.2.2.1
  set v : ℝ → ℂ := fun t => value (B.run t) with hv
  have v0 : value B.start = v 0 := rfl
  have v1 : value B.finish = v 1 := rfl
  have vs : (v 0).re = 0 := by
    show (value B.start).re = 0
    rw [start]
    show ((((if s then I.force else I.driver : ℝ)) : ℂ) * Complex.I).re = 0
    rw [re_ofReal_mul, Complex.I_re, mul_zero]
  have vf : (v 1).re = I.modulus := by
    obtain ⟨z, hz, e⟩ := finish
    have : value B.finish = z := by rw [← e]; rfl
    rw [← v1, this]; exact hz
  have vre : ∀ t ∈ Icc (0 : ℝ) 1, (v t).re ∈ Icc 0 I.modulus := by
    intro t ht
    have h1 : B.run t ∈ closure I.strip := trace ⟨t, ht, rfl⟩
    rw [fin t ht] at h1
    have h2 : v t ∈ closure {z : ℂ | z.re ∈ Ioo 0 I.modulus} := by
      have := OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image
        (X := ℂ) {z : ℂ | z.re ∈ Ioo 0 I.modulus}
      rw [this]
      exact h1
    exact closure_minimal (t := {z : ℂ | z.re ∈ Icc 0 I.modulus})
      (fun z hz => Ioo_subset_Icc_self hz) (isClosed_Icc.preimage Complex.continuous_re) h2
  have vc : ContinuousOn v (Icc 0 1) := by
    intro t ht
    refine (OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff).2 ?_
    have gt : Tendsto B.run (𝓝[Icc 0 1] t) (𝓝 (B.run t)) :=
      ((IGBlueprint.Lib.N17_2Window.continuous_run B).tendsto t).mono_left nhdsWithin_le_nhds
    rw [fin t ht] at gt
    exact gt.congr' (eventually_mem_nhdsWithin.mono fun s hs => fin s hs)
  have vi : InjOn v (Icc 0 1) := by
    intro a ha b hb e
    exact simple ha hb (by rw [fin a ha, fin b hb]; exact congrArg pt e)
  set w : ℝ → ℂ := fun t => v (projIcc 0 1 zero_le_one t) with hw
  have wc : Continuous w := (vc.comp_continuous continuous_subtype_val fun x => x.2).comp continuous_projIcc
  have wI : ∀ t ∈ Icc (0 : ℝ) 1, w t = v t := fun t ht => by
    show v (projIcc 0 1 zero_le_one t) = v t
    rw [projIcc_of_mem zero_le_one ht]
  set f : ℝ → ℂ := (I.extendedLine B).pos with hfd
  have f1 : ∀ t < 0, f t = v 0 + t := fun t ht => by
    show (if t < 0 then value B.start + t else if t ≤ 1 then value (B.run t) else value B.finish + (t - 1 : ℝ)) = _
    rw [if_pos ht, v0]
  have f2 : ∀ t ∈ Icc (0 : ℝ) 1, f t = v t := fun t ht => by
    show (if t < 0 then value B.start + t else if t ≤ 1 then value (B.run t) else value B.finish + (t - 1 : ℝ)) = _
    rw [if_neg (not_lt.2 ht.1), if_pos ht.2]
  have f3 : ∀ t, 1 < t → f t = v 1 + ((t - 1 : ℝ) : ℂ) := fun t ht => by
    show (if t < 0 then value B.start + t else if t ≤ 1 then value (B.run t) else value B.finish + (t - 1 : ℝ)) = _
    rw [if_neg (by linarith), if_neg (not_le.2 ht), v1]
  have r1 : ∀ t < 0, (f t).re = t := fun t ht => by rw [f1 t ht]; simp [vs]
  have r3 : ∀ t, 1 < t → (f t).re = I.modulus + (t - 1) := fun t ht => by rw [f3 t ht]; simp [vf]
  have fc : f = fun t : ℝ => if t ≤ 0 then v 0 + (t : ℂ) else if t ≤ 1 then w t else v 1 + ((t - 1 : ℝ) : ℂ) := by
    funext t
    by_cases h0 : t ≤ 0
    · rw [if_pos h0]
      rcases h0.lt_or_eq with h | h
      · exact f1 t h
      · subst h; rw [f2 0 (left_mem_Icc.2 zero_le_one)]; simp
    · rw [if_neg h0]
      by_cases h1 : t ≤ 1
      · have ht : t ∈ Icc (0 : ℝ) 1 := ⟨(not_le.1 h0).le, h1⟩
        rw [if_pos h1, f2 t ht, wI t ht]
      · rw [if_neg h1, f3 t (not_le.1 h1)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [fc]
    refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const fun t ht => ?_
    · refine Continuous.if_le wc (by fun_prop) continuous_id continuous_const fun t ht => ?_
      subst ht
      rw [wI 1 (right_mem_Icc.2 zero_le_one)]; simp
    · subst ht
      rw [if_pos zero_le_one, wI 0 (left_mem_Icc.2 zero_le_one)]; simp
  · have kind : ∀ t, (t < 0 ∧ (f t).re < 0) ∨ (t ∈ Icc (0 : ℝ) 1 ∧ (f t).re ∈ Icc 0 I.modulus) ∨
        (1 < t ∧ I.modulus < (f t).re) := by
      intro t
      rcases lt_or_ge t 0 with h | h
      · exact Or.inl ⟨h, by rw [r1 t h]; exact h⟩
      rcases le_or_gt t 1 with h' | h'
      · exact Or.inr (Or.inl ⟨⟨h, h'⟩, by rw [f2 t ⟨h, h'⟩]; exact vre t ⟨h, h'⟩⟩)
      · exact Or.inr (Or.inr ⟨h', by rw [r3 t h']; linarith⟩)
    intro a b e
    have er : (f a).re = (f b).re := by rw [e]
    rcases kind a with ⟨a0, a1⟩ | ⟨a0, a1⟩ | ⟨a0, a1⟩ <;> rcases kind b with ⟨b0, b1⟩ | ⟨b0, b1⟩ | ⟨b0, b1⟩
    · rwa [r1 a a0, r1 b b0] at er
    · exact absurd b1.1 (by rw [← er]; exact not_le.2 a1)
    · exact absurd b1 (not_lt.2 (by rw [← er]; linarith))
    · exact absurd a1.1 (by rw [er]; exact not_le.2 b1)
    · rw [f2 a a0, f2 b b0] at e
      exact vi a0 b0 e
    · exact absurd a1.2 (by rw [er]; exact not_le.2 b1)
    · exact absurd a1 (not_lt.2 (by rw [er]; linarith))
    · exact absurd b1.2 (by rw [← er]; exact not_le.2 a1)
    · rw [r3 a a0, r3 b b0] at er
      linarith
  · refine Tendsto.congr' ((eventually_lt_atBot (0 : ℝ)).mono fun t ht => ?_) tendsto_id
    exact (r1 t ht).symm
  · have : Tendsto (fun t : ℝ => I.modulus + (t - 1)) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_atTop_add_const_right _ (-1) tendsto_id)
    refine Tendsto.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun t ht => ?_) this
    exact (r3 t ht).symm

/-- An arc which lies on two proper lines is shared by them. -/
theorem arc_shared {a b : Passage} (ha : ProperLine a.pos) (hb : ProperLine b.pos) (ai : a.I = univ) (bi : b.I = univ)
    {e : ℝ → ℂ} (ec : Continuous e) {c d : ℝ} (cd : c < d) (ei : InjOn e (Icc c d))
    (h1 : ∀ t ∈ Icc c d, e t ∈ range a.pos) (h2 : ∀ t ∈ Icc c d, e t ∈ range b.pos) : a.sharedAny b := by
  have key : ∀ e : ℝ → ℂ, Continuous e → InjOn e (Icc c d) → (∀ t ∈ Icc c d, e t ∈ range a.pos) →
      (∀ t ∈ Icc c d, e t ∈ range b.pos) → ∃ s u t v : ℝ, a.pos s = e c ∧ a.pos u = e d ∧ s ≠ u ∧ t ≠ v ∧
        a.piece s u = b.piece t v := by
    intro e ec ei h1 h2
    obtain ⟨s, u, su, es, eu, E1⟩ := piece_on_line ha cd ec ei h1
    obtain ⟨t, v, tv, -, -, E2⟩ := piece_on_line hb cd ec ei h2
    exact ⟨s, u, t, v, es, eu, su, tv, E1.symm.trans E2⟩
  obtain ⟨s, u, t, v, es, eu, su, tv, E⟩ := key e ec ei h1 h2
  rcases su.lt_or_gt with h | h
  · exact ⟨s, ai ▸ mem_univ _, u, ai ▸ mem_univ _, t, bi ▸ mem_univ _, v, bi ▸ mem_univ _, h, tv, E⟩
  · have flip : ∀ x ∈ Icc c d, c + d - x ∈ Icc c d := fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩
    obtain ⟨s', u', t', v', es', eu', -, tv', E'⟩ := key (fun x => e (c + d - x))
      (ec.comp (continuous_const.sub continuous_id))
      (fun x hx y hy h => by
        have := ei (flip x hx) (flip y hy) h
        linarith)
      (fun x hx => h1 _ (flip x hx)) (fun x hx => h2 _ (flip x hx))
    have e1 : s' = u := ha.inj (by rw [es', eu]; exact congrArg e (by ring))
    have e2 : u' = s := ha.inj (by rw [eu', es]; exact congrArg e (by ring))
    rw [e1, e2] at E'
    exact ⟨u, ai ▸ mem_univ _, s, ai ▸ mem_univ _, t', bi ▸ mem_univ _, v', bi ▸ mem_univ _, h, tv', E'⟩

/-- A point of the closures of both sides is on the line. -/
theorem mem_range_of_sides {f : ℝ → ℂ} (hf : ProperLine f) {z : ℂ} (hu : z ∈ closure (upSet f))
    (hd : z ∈ closure (downSet f)) : z ∈ range f := by
  by_contra h
  obtain ⟨-, -, hdisj, -⟩ := hf.sides
  exact disjoint_left.1 hdisj (mem_up hf hu h) (mem_down hf hd h)

theorem forceRead : ForceRead := by
  intro I J A B G T Φ Φc g hc hsec hB ho hfin _
  have hI := g.markI
  have hJ := g.markJ
  have hr := g.reads
  have h := read_facts I J Φ hI hJ g.outer hr.1 hr.2.1
  have mI : 0 < I.modulus := h.posI
  have mJ : 0 < J.modulus := h.posJ
  have π3 := Real.pi_gt_three
  have d1 : I.driver ≤ I.force := by
    have := hI.2.2.2.2.2.2.1.1
    linarith
  have d2 : I.force ≤ I.driver + fullTurn := by
    have := hI.2.2.2.2.2.2.1.2
    linarith
  have j1 : J.driver ≤ J.force := by
    have := hJ.2.2.2.2.2.2.1.1
    linarith
  have j2 : J.force ≤ J.driver + 2 * π := by
    have := hJ.2.2.2.2.2.2.1.2
    have e : (fullTurn : ℝ) = 2 * π := rfl
    linarith
  -- boundary values
  have zre : ∀ y : ℝ, ((y : ℂ) * Complex.I).re = 0 := fun y => by simp
  have zmem : ∀ y : ℝ, (y : ℂ) * Complex.I ∈ closedStrip J.modulus := fun y =>
    show ((y : ℂ) * Complex.I).re ∈ Icc 0 J.modulus by rw [zre]; exact ⟨le_rfl, mJ.le⟩
  have nb : ∀ y : ℝ, (𝓝[strip J.modulus] ((y : ℂ) * Complex.I)).NeBot := by
    intro y
    refine mem_closure_iff_nhdsWithin_neBot.1 (Metric.mem_closure_iff.2 fun r hr => ?_)
    set x : ℝ := min (r / 2) (J.modulus / 2) with hx
    have hx0 : 0 < x := lt_min (by linarith) (by linarith)
    refine ⟨(x : ℂ) + (y : ℂ) * Complex.I, ?_, ?_⟩
    · show ((x : ℂ) + (y : ℂ) * Complex.I).re ∈ Ioo 0 J.modulus
      have e2 : ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by simp
      rw [e2]
      exact ⟨hx0, lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
    · rw [dist_comm, dist_eq_norm, add_sub_cancel_right, Complex.norm_real, Real.norm_of_nonneg hx0.le]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have sub : strip J.modulus ⊆ closedStrip J.modulus := fun z hz => ⟨hz.1.le, hz.2.le⟩
  have lim : ∀ y : ℝ, Tendsto Φ (𝓝[strip J.modulus] ((y : ℂ) * Complex.I)) (𝓝 (Φc (y * Complex.I))) := by
    intro y
    exact ((hc.cont _ (zmem y)).mono_left (nhdsWithin_mono _ sub)).congr'
      (eventually_mem_nhdsWithin.mono fun z hz => hc.eq hz)
  have Ec : Continuous fun y : ℝ => Φc (y * Complex.I) :=
    hc.cont.comp_continuous (Complex.continuous_ofReal.mul continuous_const) zmem
  -- one turn is one turn
  obtain ⟨k0, hk0, hs⟩ := h.shift
  have k1 : k0 = 1 := by
    obtain ⟨M, hM⟩ := hc.near
    by_contra hk
    have w0 : ((J.modulus / 2 : ℝ) : ℂ) ∈ strip J.modulus := by
      show ((J.modulus / 2 : ℝ) : ℂ).re ∈ Ioo 0 J.modulus
      rw [ofReal_re]; exact ⟨by linarith, by linarith⟩
    set w : ℂ := ((J.modulus / 2 : ℝ) : ℂ) with hw
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * M)
    have wn := add_int_mem w0 (n : ℤ)
    have a1 := hM w (sub w0)
    have a2 := hM _ (sub wn)
    rw [hc.eq w0] at a1
    rw [hc.eq wn, hs w w0, add_int_im] at a2
    have e : (Φ w + ((n : ℤ) : ℂ) * (k0 : ℂ) * τ).im = (Φ w).im + (n : ℝ) * (k0 : ℝ) * (2 * π) := by
      have : ((n : ℤ) : ℂ) * (k0 : ℂ) * τ = (((n : ℤ) * k0 : ℤ) : ℂ) * τ := by push_cast; ring
      rw [this, add_int_im]; push_cast; ring
    rw [e] at a2
    have hk' : (1 : ℝ) ≤ |(k0 : ℝ) - 1| := by
      have : (1 : ℤ) ≤ |k0 - 1| := Int.one_le_abs (sub_ne_zero.2 hk)
      exact_mod_cast this
    have d : |(n : ℝ) * ((k0 : ℝ) - 1) * (2 * π)| ≤ 2 * M := by
      have e2 : (n : ℝ) * ((k0 : ℝ) - 1) * (2 * π) =
          ((Φ w).im + (n : ℝ) * (k0 : ℝ) * (2 * π) - (w.im + ((n : ℤ) : ℝ) * (2 * π))) - ((Φ w).im - w.im) := by
        push_cast; ring
      rw [e2]
      refine (abs_sub _ _).trans ?_
      linarith
    rw [abs_mul, abs_mul, Nat.abs_cast, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at d
    have : (n : ℝ) ≤ (n : ℝ) * |(k0 : ℝ) - 1| * (2 * π) := by
      have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have : (n : ℝ) * 1 * 1 ≤ (n : ℝ) * |(k0 : ℝ) - 1| * (2 * π) := by
        gcongr
        linarith [Real.pi_gt_three]
      linarith
    linarith
  have per : ∀ (y : ℝ) (n : ℤ), Φc (((y + n * (2 * π) : ℝ) : ℂ) * Complex.I) = Φc (y * Complex.I) + n * τ := by
    intro y n
    have e : ((y + n * (2 * π) : ℝ) : ℂ) * Complex.I = (y : ℂ) * Complex.I + n * τ := by
      simp [τ]; ring
    have move : Tendsto (fun w : ℂ => w + n * τ) (𝓝[strip J.modulus] ((y : ℂ) * Complex.I))
        (𝓝[strip J.modulus] (((y + n * (2 * π) : ℝ) : ℂ) * Complex.I)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun w hw => add_int_mem hw n⟩
      rw [e]
      exact ((continuous_id.add continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
    have a1 := (lim (y + n * (2 * π))).comp move
    have a2 : Tendsto (Φ ∘ fun w : ℂ => w + n * τ) (𝓝[strip J.modulus] ((y : ℂ) * Complex.I))
        (𝓝 (Φc (y * Complex.I) + n * τ)) := by
      refine ((lim y).add_const (n * τ)).congr' (eventually_mem_nhdsWithin.mono fun w hw => ?_)
      show Φ w + n * τ = Φ (w + n * τ)
      rw [hs w hw, k1]; push_cast; ring
    haveI := nb y
    exact tendsto_nhds_unique a1 a2
  -- the three lines
  have gfin : ∀ t ∈ Icc (0 : ℝ) 1, G.run t = pt (value (G.run t)) := by
    intro t ht
    rcases hsec.trace ⟨t, ht, rfl⟩ with (⟨z, -, e⟩ | ⟨z, -, e⟩) | ⟨z, -, e⟩ <;>
      (rw [← e]; rfl)
  have pa : ProperLine (I.extendedLine B).pos := by
    have hb := ho.1 false
    simp only [Bool.false_eq_true, if_false] at hb
    exact properLine_ext' g.markI hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hfin
  have pb : ProperLine (I.extendedLine G).pos := by
    have hb := ho.1 true
    simp only [if_true] at hb
    exact properLine_ext' g.markI hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 gfin
  set a := I.extendedLine B with ha
  set b := I.extendedLine G with hbd
  set f0 : ℝ → ℂ := (a.translate 0).pos with hf0
  set f1 : ℝ → ℂ := (a.translate 1).pos with hf1
  set fg : ℝ → ℂ := (b.translate 0).pos with hfg
  have p0 : ProperLine f0 := IGBlueprint.Lib.N29_2.properLine_deck pa 0
  have p1 : ProperLine f1 := IGBlueprint.Lib.N29_2.properLine_deck pa 1
  have pg : ProperLine fg := IGBlueprint.Lib.N29_2.properLine_deck pb 0
  have ord := ho.2.2 0
  simp only [zero_add] at ord
  obtain ⟨low0, low1, ns0, ns1⟩ := ord
  have D0g : downSet f0 ⊆ downSet fg := low0.1
  have Ug0 : upSet fg ⊆ upSet f0 := low0.2.1
  have R0 : range f0 ⊆ closure (downSet fg) := low0.2.2.1
  have Rg0 : range fg ⊆ closure (upSet f0) := low0.2.2.2
  have Dg1 : downSet fg ⊆ downSet f1 := low1.1
  have U1g : upSet f1 ⊆ upSet fg := low1.2.1
  have Rg1 : range fg ⊆ closure (downSet f1) := low1.2.2.1
  have R1 : range f1 ⊆ closure (upSet fg) := low1.2.2.2
  have f00 : f0 = a.pos := by
    funext t
    show deck 0 (a.pos t) = a.pos t
    simp [deck]
  have fgb : fg = b.pos := by
    funext t
    show deck 0 (b.pos t) = b.pos t
    simp [deck]
  have btw : between I B = upSet f0 ∩ downSet f1 := by rw [f00]; rfl
  -- the base on the two sides of line 2
  obtain ⟨gU, gD, gdisj, gcov, -, -, ⟨Y1, hY1⟩, ⟨Y2, hY2⟩⟩ := pg.sides
  have gstart : value G.start = (I.force : ℂ) * Complex.I := by
    rw [hsec.start]; rfl
  -- a point of the line left of the base is at the height of the force mark
  have left : ∀ t : ℝ, (fg t).re < 0 → (fg t).im = I.force := by
    intro t ht
    rw [fgb] at ht ⊢
    have e : b.pos t = if t < 0 then value G.start + t else if t ≤ 1 then value (G.run t)
        else value G.finish + (t - 1 : ℝ) := rfl
    by_cases h0 : t < 0
    · rw [e, if_pos h0, gstart]; simp
    exfalso
    rw [e, if_neg h0] at ht
    have gre : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ (value (G.run u)).re := by
      intro u hu
      have m := hsec.trace ⟨u, hu, rfl⟩
      rw [gfin u hu] at m
      rcases m with (⟨z, hz, e⟩ | ⟨z, hz, e⟩) | ⟨z, hz, e⟩ <;>
        rw [← OnePoint.coe_injective e]
      · exact hz.1.le
      · exact le_of_eq (Eq.symm hz)
      · exact le_of_lt (lt_of_lt_of_eq mI (Eq.symm hz))
    by_cases h1 : t ≤ 1
    · rw [if_pos h1] at ht
      exact absurd (gre t ⟨not_lt.1 h0, h1⟩) (not_le.2 ht)
    · rw [if_neg h1] at ht
      have f1' : 0 ≤ (value G.finish).re := gre 1 (right_mem_Icc.2 zero_le_one)
      rw [add_re, ofReal_re] at ht
      linarith [not_le.1 h1]
  have base : ∀ s : ℝ, (s < I.force → (s : ℂ) * Complex.I ∈ closure (downSet fg)) ∧
      (I.force < s → (s : ℂ) * Complex.I ∈ closure (upSet fg)) := by
    intro s
    -- the point just left of the base
    have near : ∀ Q : Set ℂ, (∀ t : ℝ, t < 0 → ((t : ℂ) + (s : ℂ) * Complex.I) ∈ Q) →
        (s : ℂ) * Complex.I ∈ closure Q := by
      intro Q hQ
      have t0 : Tendsto (fun t : ℝ => (t : ℂ) + (s : ℂ) * Complex.I) (𝓝[<] (0 : ℝ)) (𝓝 ((s : ℂ) * Complex.I)) := by
        have c : Continuous fun t : ℝ => (t : ℂ) + (s : ℂ) * Complex.I :=
          Complex.continuous_ofReal.add continuous_const
        have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Iio (0 : ℝ)))
        simpa using this
      exact mem_closure_of_tendsto t0 (eventually_mem_nhdsWithin.mono fun t ht => hQ t ht)
    have quad : ∀ (P : ℝ → Prop), Convex ℝ {z : ℂ | P z.im} → (∀ y, P y → y ≠ I.force) →
        ∀ (S S' : Set ℂ), IsOpen S → IsOpen S' → Disjoint S S' → S ∪ S' = (range fg)ᶜ →
        (∃ y : ℝ, P y ∧ (y : ℂ) * Complex.I ∈ S) → P s →
        ∀ t : ℝ, t < 0 → ((t : ℂ) + (s : ℂ) * Complex.I) ∈ S := by
      intro P cv nf S S' oS oS' dis cov ⟨y, Py, hy⟩ Ps t ht
      set Q : Set ℂ := {z : ℂ | z.re < 0} ∩ {z : ℂ | P z.im} with hQ
      have Qc : IsPreconnected Q := ((convex_halfSpace_re_lt 0).inter cv).isPreconnected
      have Qs : Q ⊆ S ∪ S' := by
        rw [cov]
        rintro z ⟨z1, z2⟩ ⟨u, e⟩
        have := left u (by rw [e]; exact z1)
        rw [e] at this
        exact nf _ z2 this
      have meet : (Q ∩ S).Nonempty := by
        obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 oS _ hy
        refine ⟨((-(r / 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I, ⟨?_, ?_⟩, hr ?_⟩
        · show (((-(r / 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I).re < 0
          simp; linarith
        · show P (((-(r / 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I).im
          simpa using Py
        · rw [mem_ball, dist_eq_norm, add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs, abs_neg,
            abs_of_pos (half_pos r0)]
          linarith
      refine Qc.subset_left_of_subset_union oS oS' dis Qs meet ⟨?_, ?_⟩
      · show ((t : ℂ) + (s : ℂ) * Complex.I).re < 0
        simpa using ht
      · show P ((t : ℂ) + (s : ℂ) * Complex.I).im
        simpa using Ps
    constructor
    · intro hsf
      refine near _ (quad (fun y => y < I.force) (convex_halfSpace_im_lt _) (fun y hy => hy.ne) _ _ gD gU
        gdisj.symm (by rw [union_comm]; exact gcov) ?_ hsf)
      refine ⟨min Y2 (I.force - 1), ?_, hY2 _ (min_le_left _ _)⟩
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    · intro hsf
      refine near _ (quad (fun y => I.force < y) (convex_halfSpace_im_gt _) (fun y hy => hy.ne') _ _ gU gD
        gdisj gcov ?_ hsf)
      refine ⟨max Y1 (I.force + 1), ?_, hY1 _ (le_max_left _ _)⟩
      exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  -- the closed statements at the force mark
  have edge : ∀ (S : Set ℂ) (c d : ℝ), c < d → (∀ s ∈ Ioo c d, (s : ℂ) * Complex.I ∈ closure S) →
      ∀ s ∈ Icc c d, (s : ℂ) * Complex.I ∈ closure S := by
    intro S c d cd hS s hs'
    have cl : IsClosed {s : ℝ | (s : ℂ) * Complex.I ∈ closure S} :=
      isClosed_closure.preimage (Complex.continuous_ofReal.mul continuous_const)
    have := closure_minimal (s := Ioo c d) hS cl
    rw [closure_Ioo cd.ne] at this
    exact this hs'
  have baseD : ∀ s : ℝ, s ≤ I.force → (s : ℂ) * Complex.I ∈ closure (downSet fg) := fun s hs' =>
    edge _ (s - 1) I.force (by linarith) (fun u hu => (base u).1 hu.2) s ⟨by linarith, hs'⟩
  have baseU : ∀ s : ℝ, I.force ≤ s → (s : ℂ) * Complex.I ∈ closure (upSet fg) := fun s hs' =>
    edge _ I.force (s + 1) (by linarith) (fun u hu => (base u).2 hu.1) s ⟨hs', by linarith⟩
  -- the grown piece
  obtain ⟨-, -, hpt, -, -, -, hBstart, -, -, -⟩ := line_facts I J A T hI g.line g.time g.stub
  set P := A.part 0 T with hP
  set α : ℝ → ℂ := fun u => value (P.run u) with hα
  have Ptr : P.trace ⊆ B.trace := by
    have pre : ∀ {x y : Curve}, x.Prefix y → x.trace ⊆ y.trace := by
      rintro x y ⟨t, ht, rfl⟩ _ ⟨s, hs', rfl⟩
      exact ⟨t * s, unitInterval.mul_mem ht hs', (IGBlueprint.Lib.N1_1.part_run y ht hs').symm⟩
    have PA : P.Prefix A := ⟨T, ⟨g.time.1.le, g.time.2.le⟩, rfl⟩
    exact (pre PA).trans (pre hB)
  have αf : ∀ u ∈ Icc (0 : ℝ) 1, α u ∈ range f0 := by
    intro u hu
    obtain ⟨t, ht, e⟩ := Ptr ⟨u, hu, rfl⟩
    refine ⟨t, ?_⟩
    rw [f00]
    show (if t < 0 then value B.start + t else if t ≤ 1 then value (B.run t) else value B.finish + (t - 1 : ℝ)) = _
    rw [if_neg (not_lt.2 ht.1), if_pos ht.2, e]
  have αf1 : ∀ u ∈ Icc (0 : ℝ) 1, α u + τ ∈ range f1 := by
    intro u hu
    obtain ⟨t, e⟩ := αf u hu
    refine ⟨t, ?_⟩
    have e' : a.pos t = α u := by rw [← f00]; exact e
    show deck 1 (a.pos t) = α u + τ
    rw [e']
    simp [deck, fullTurn, τ]
  have hBS : ∀ p ∈ P.trace, ∃ z, p = pt z := by
    rintro p ⟨u, hu, rfl⟩
    exact ⟨_, hpt u hu⟩
  have hval : ∀ z : ℂ, pt z ∈ P.trace → ∃ u ∈ Icc (0 : ℝ) 1, z = α u := by
    rintro z ⟨u, hu, e⟩
    refine ⟨u, hu, ?_⟩
    show z = value (P.run u)
    rw [e]; rfl
  have arm1 : ∀ z : ℂ, pt z ∈ (I.pieces P true).1.trace →
      (∃ s ∈ Icc I.driver I.force, z = s * Complex.I) ∨ ∃ u ∈ Icc (0 : ℝ) 1, z = α u := by
    intro z hz
    obtain ⟨htl, hfl⟩ := edge_line I.force I.driver
    have hj : ((linePiece I.force I.driver).map (atInfinity (fun z => z * Complex.I))).finish = P.start := by
      rw [hfl, hBstart]
    have e : (I.pieces P true).1.trace
        = ((linePiece I.force I.driver).map (atInfinity (fun z => z * Complex.I))).trace ∪ P.trace :=
      IGBlueprint.Lib.N42_1JoinGeometry.trace_join hj
    rw [e] at hz
    rcases hz with hz | hz
    · obtain ⟨_, ⟨s, hs', rfl⟩, e'⟩ := htl hz
      rw [uIcc_of_ge d1] at hs'
      exact Or.inl ⟨s, hs', (OnePoint.coe_injective e').symm⟩
    · exact Or.inr (hval z hz)
  have arm2 : ∀ z : ℂ, pt z ∈ (I.pieces P true).2.trace →
      (∃ s ∈ Icc I.force (I.driver + 2 * Real.pi), z = s * Complex.I) ∨ ∃ u ∈ Icc (0 : ℝ) 1, z = α u + τ := by
    intro z hz
    obtain ⟨htl, hfl⟩ := edge_line I.force (I.driver + fullTurn)
    have hdc : ContinuousOn (atInfinity (deck 1)) P.trace :=
      contOn_atInf (f := deck 1) (continuous_id.add continuous_const) hBS
    have hdk : ∀ w : ℂ, deck 1 w = w + τ := by
      intro w
      simp [deck, fullTurn, τ]
    have hj : ((linePiece I.force (I.driver + fullTurn)).map (atInfinity (fun z => z * Complex.I))).finish
        = (AnnularCut.liftShift P 1).start := by
      rw [hfl]
      show _ = (P.map (atInfinity (deck 1))).start
      rw [IGBlueprint.Lib.N27_4.start_map_eq (IGBlueprint.Lib.N27_3Fin.isCompact_trace P) subset_rfl hdc, hBstart]
      show _ = pt (deck 1 (I.driver * Complex.I))
      rw [hdk]
      congr 1
      simp [fullTurn, τ]
      ring
    have e : (I.pieces P true).2.trace
        = ((linePiece I.force (I.driver + fullTurn)).map (atInfinity (fun z => z * Complex.I))).trace
          ∪ (AnnularCut.liftShift P 1).trace :=
      IGBlueprint.Lib.N42_1JoinGeometry.trace_join hj
    rw [e] at hz
    rcases hz with hz | hz
    · obtain ⟨_, ⟨s, hs', rfl⟩, e'⟩ := htl hz
      rw [uIcc_of_le d2] at hs'
      exact Or.inl ⟨s, hs', (OnePoint.coe_injective e').symm⟩
    · have e2 : (AnnularCut.liftShift P 1).trace = atInfinity (deck 1) '' P.trace := trace_map' P _ hdc
      rw [e2] at hz
      obtain ⟨p, hp, e'⟩ := hz
      obtain ⟨w, rfl⟩ := hBS p hp
      obtain ⟨u, hu, e3⟩ := hval w hp
      have : deck 1 w = z := OnePoint.coe_injective e'
      exact Or.inr ⟨u, hu, by rw [← this, hdk, e3]⟩
  -- the boundary values below and above the force mark of `J`
  obtain ⟨-, -, -, -, h1, h2⟩ := g.reads
  have v1 : ∀ y ∈ Icc J.driver J.force,
      (∃ s ∈ Icc I.driver I.force, Φc (y * Complex.I) = s * Complex.I) ∨
        ∃ u ∈ Icc (0 : ℝ) 1, Φc (y * Complex.I) = α u := by
    intro y hy
    obtain ⟨z, m, t⟩ := h1 y hy
    haveI : (𝓝[J.openStrip] ((y : ℂ) * Complex.I)).NeBot := nb y
    have : z = Φc (y * Complex.I) := tendsto_nhds_unique t (lim y)
    exact arm1 _ (this ▸ m)
  have v2 : ∀ y ∈ Icc J.force (J.driver + 2 * π),
      (∃ s ∈ Icc I.force (I.driver + 2 * Real.pi), Φc (y * Complex.I) = s * Complex.I) ∨
        ∃ u ∈ Icc (0 : ℝ) 1, Φc (y * Complex.I) = α u + τ := by
    intro y hy
    obtain ⟨z, m, t⟩ := h2 y hy
    haveI : (𝓝[J.openStrip] ((y : ℂ) * Complex.I)).NeBot := nb y
    have : z = Φc (y * Complex.I) := tendsto_nhds_unique t (lim y)
    exact arm2 _ (this ▸ m)
  have one : ∀ y : ℝ, Φc (((y + 2 * π : ℝ) : ℂ) * Complex.I) = Φc (y * Complex.I) + τ := by
    intro y
    have := per y 1
    simpa using this
  have low : ∀ y ∈ Icc (J.force - π) J.force, Φc (y * Complex.I) ∈ closure (downSet fg) := by
    intro y hy
    by_cases hyd : J.driver ≤ y
    · rcases v1 y ⟨hyd, hy.2⟩ with ⟨s, hs', e⟩ | ⟨u, hu, e⟩
      · rw [e]; exact baseD s hs'.2
      · rw [e]; exact R0 (αf u hu)
    have hy2 : y + 2 * π ∈ Icc J.force (J.driver + 2 * π) :=
      ⟨by linarith [hy.1], by linarith [not_le.1 hyd]⟩
    have e1 := one y
    rcases v2 _ hy2 with ⟨s, hs', e⟩ | ⟨u, hu, e⟩
    · have : Φc (y * Complex.I) = ((s - 2 * π : ℝ) : ℂ) * Complex.I := by
        have e3 : ((s - 2 * π : ℝ) : ℂ) * Complex.I = (s : ℂ) * Complex.I - τ := by
          simp [τ]; ring
        rw [e3, ← e, e1]; ring
      rw [this]
      exact baseD _ (by linarith [hs'.2])
    · have : Φc (y * Complex.I) = α u := by
        rw [e1] at e
        exact add_right_cancel e
      rw [this]
      exact R0 (αf u hu)
  have high : ∀ y ∈ Icc J.force (J.force + π), Φc (y * Complex.I) ∈ closure (upSet fg) := by
    intro y hy
    by_cases hyd : y ≤ J.driver + 2 * π
    · rcases v2 y ⟨hy.1, hyd⟩ with ⟨s, hs', e⟩ | ⟨u, hu, e⟩
      · rw [e]; exact baseU s hs'.1
      · rw [e]; exact R1 (αf1 u hu)
    have hy2 : y - 2 * π ∈ Icc J.driver J.force :=
      ⟨by linarith [not_le.1 hyd], by linarith [hy.2]⟩
    have e1 := one (y - 2 * π)
    rw [sub_add_cancel] at e1
    rcases v1 _ hy2 with ⟨s, hs', e⟩ | ⟨u, hu, e⟩
    · have : Φc (y * Complex.I) = ((s + 2 * π : ℝ) : ℂ) * Complex.I := by
        rw [e1, e]; simp [τ]; ring
      rw [this]
      have e2 : (fullTurn : ℝ) = 2 * π := rfl
      exact baseU _ (by linarith [hs'.1])
    · rw [e1, e]
      exact R1 (αf1 u hu)
  -- suppose the image of a half disc at the force mark misses the region between
  refine ⟨zmem _, ?_⟩
  by_contra hcon
  obtain ⟨ε, ε0, hε⟩ : ∃ ε > 0, ∀ w ∈ J.openStrip, w ∈ ball ((J.force : ℂ) * Complex.I) ε → Φ w ∉ between I B := by
    rw [Metric.mem_closure_iff] at hcon
    push Not at hcon
    obtain ⟨ε, ε0, hε⟩ := hcon
    refine ⟨ε, ε0, fun w w1 w2 w3 => ?_⟩
    have := hε w ⟨w1, w3⟩
    rw [mem_ball, dist_comm] at w2
    exact absurd w2 (not_lt.2 this)
  set D : Set ℂ := strip J.modulus ∩ ball ((J.force : ℂ) * Complex.I) ε with hD
  have Do : IsOpen D := (isOpen_strip _).inter isOpen_ball
  have Dc : IsPreconnected D := ((convex_strip J.modulus).inter (convex_ball _ _)).isPreconnected
  have dy : ∀ y : ℝ, |y - J.force| < ε → (y : ℂ) * Complex.I ∈ ball ((J.force : ℂ) * Complex.I) ε := by
    intro y hy
    rw [mem_ball, dist_eq_norm, ← sub_mul, norm_mul, Complex.norm_I, mul_one, ← ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    exact hy
  have img : ∀ y : ℝ, |y - J.force| < ε → Φc (y * Complex.I) ∈ closure (Φ '' D) := by
    intro y hy
    haveI := nb y
    refine mem_closure_of_tendsto (lim y) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds (dy y hy))] with w w1 w2
    exact mem_image_of_mem _ ⟨w1, w2⟩
  have Vo : IsOpen (Φ '' D) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨w, hw, rfl⟩
    have an := (h.differentiableOn.analyticOnNhd (isOpen_strip _)) w hw.1
    have le := an.eventually_constant_or_nhds_le_map_nhds.resolve_left (h.not_const_near hw.1)
    exact le (image_mem_map (Do.mem_nhds hw))
  have Vc : IsPreconnected (Φ '' D) := Dc.image Φ (h.cont.mono inter_subset_left)
  have Vne : (Φ '' D).Nonempty := by
    have : (J.force : ℂ) * Complex.I ∈ closure (strip J.modulus) :=
      mem_closure_iff_nhdsWithin_neBot.2 (nb J.force)
    obtain ⟨w, w1, w2⟩ := mem_closure_iff.1 this _ isOpen_ball (mem_ball_self ε0)
    exact ⟨Φ w, w, ⟨w2, w1⟩, rfl⟩
  have Vb : ∀ z ∈ Φ '' D, z ∉ upSet f0 ∩ downSet f1 := by
    rintro _ ⟨w, hw, rfl⟩ hz
    exact hε w hw.1 hw.2 (btw ▸ hz)
  obtain ⟨U0o, D0o, dis0, cov0, -⟩ := p0.sides
  obtain ⟨U1o, D1o, dis1, cov1, -⟩ := p1.sides
  have I0 : (a.translate 0).I = univ := rfl
  have I1 : (a.translate 1).I = univ := rfl
  have IG : (b.translate 0).I = univ := rfl
  -- an open set which meets a line in points of line 2 only would give a shared arc
  have arcOf : ∀ f : ℝ → ℂ, ProperLine f → ∀ V : Set ℂ, IsOpen V → (∀ z ∈ V, z ∈ range f → z ∈ range fg) →
      ∀ z ∈ V, z ∈ range f → ∃ c d : ℝ, c < d ∧ ∀ t ∈ Icc c d, f t ∈ range fg := by
    intro f pf V oV hV z zV ⟨s, es⟩
    have : f ⁻¹' V ∈ 𝓝 s := pf.cont.continuousAt.preimage_mem_nhds (es.symm ▸ oV.mem_nhds zV)
    obtain ⟨r, r0, hr⟩ := Metric.mem_nhds_iff.1 this
    refine ⟨s - r / 2, s + r / 2, by linarith, fun t ht => hV _ (hr ?_) (mem_range_self t)⟩
    rw [mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have both : ∀ z, z ∈ range f0 → z ∈ range f1 → z ∈ range fg := fun z z0 z1 =>
    mem_range_of_sides pg (R1 z1) (R0 z0)
  have on01 : ∀ z ∈ Φ '' D, z ∈ range f0 → z ∈ range f1 := by
    intro z zV z0
    by_contra z1
    have zD : z ∈ downSet f1 :=
      mem_down p1 (closure_mono Dg1 (R0 z0)) z1
    have zU : z ∈ closure (upSet f0) := (p0.subset_closure_sides z0).1
    obtain ⟨x, ⟨xV, xD⟩, xU⟩ := mem_closure_iff.1 zU _ (Vo.inter D1o) ⟨zV, zD⟩
    exact Vb x xV ⟨xU, xD⟩
  have on10 : ∀ z ∈ Φ '' D, z ∈ range f1 → z ∈ range f0 := by
    intro z zV z1
    by_contra z0
    have zU : z ∈ upSet f0 := mem_up p0 (closure_mono Ug0 (R1 z1)) z0
    have zD : z ∈ closure (downSet f1) := (p1.subset_closure_sides z1).2
    obtain ⟨x, ⟨xV, xU⟩, xD⟩ := mem_closure_iff.1 zD _ (Vo.inter U0o) ⟨zV, zU⟩
    exact Vb x xV ⟨xU, xD⟩
  have off0 : ∀ z ∈ Φ '' D, z ∉ range f0 := by
    intro z zV z0
    obtain ⟨c, d, cd, hh⟩ := arcOf f0 p0 _ Vo (fun x xV x0 => both x x0 (on01 x xV x0)) z zV z0
    exact ns0 (arc_shared (a := a.translate 0) (b := b.translate 0) p0 pg I0 IG p0.cont cd p0.inj.injOn
      (fun t _ => mem_range_self t) hh)
  have off1 : ∀ z ∈ Φ '' D, z ∉ range f1 := by
    intro z zV z1
    obtain ⟨c, d, cd, hh⟩ := arcOf f1 p1 _ Vo (fun x xV x1 => both x (on10 x xV x1) x1) z zV z1
    exact ns1 (arc_shared (a := b.translate 0) (b := a.translate 1) pg p1 IG I1 p1.cont cd p1.inj.injOn
      hh (fun t _ => mem_range_self t))
  have side : Φ '' D ⊆ upSet f1 ∨ Φ '' D ⊆ downSet f0 := by
    have s0 : Φ '' D ⊆ upSet f0 ∪ downSet f0 := fun z hz => cov0.symm ▸ off0 z hz
    have s1 : Φ '' D ⊆ upSet f1 ∪ downSet f1 := fun z hz => cov1.symm ▸ off1 z hz
    by_cases m : (Φ '' D ∩ upSet f0).Nonempty
    · have U := Vc.subset_left_of_subset_union U0o D0o dis0 s0 m
      refine Or.inl (Vc.subset_left_of_subset_union U1o D1o dis1 s1 ?_)
      obtain ⟨z, hz⟩ := Vne
      rcases s1 hz with h' | h'
      · exact ⟨z, hz, h'⟩
      · exact absurd ⟨U hz, h'⟩ (Vb z hz)
    · exact Or.inr fun z hz => (s0 hz).resolve_left fun h' => m ⟨z, hz, h'⟩
  set e : ℝ → ℂ := fun y => Φc (y * Complex.I) with he
  -- a short interval of heights on which the boundary values are injective
  have inj := (base_inj g hc).1
  set η : ℝ := min (ε / 2) 1 with hη
  have η0 : 0 < η := lt_min (by linarith) one_pos
  have ηε : η < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have η1 : η ≤ 1 := min_le_right _ _
  rcases side with sd | sd
  · have arc : ∃ c d : ℝ, c < d ∧ InjOn e (Icc c d) ∧ Icc c d ⊆ Icc (J.force - η) J.force := by
      by_cases hf : J.driver < J.force
      · refine ⟨max J.driver (J.force - η), J.force, max_lt hf (by linarith), ?_,
          Icc_subset_Icc (le_max_right _ _) le_rfl⟩
        refine (inj 0).mono (Icc_subset_Icc ?_ ?_)
        · simp
        · simpa using j2
      · have e0 : J.force = J.driver := le_antisymm (not_lt.1 hf) j1
        refine ⟨J.force - η, J.force, by linarith, ?_, subset_rfl⟩
        refine (inj (-1)).mono (Icc_subset_Icc ?_ ?_)
        · push_cast; linarith
        · push_cast; linarith
    obtain ⟨c, d, cd, ei, sub'⟩ := arc
    have all : ∀ y ∈ Icc c d, e y ∈ range f1 ∧ e y ∈ range fg := by
      intro y hy
      have hy' := sub' hy
      have yε : |y - J.force| < ε := by
        rw [abs_lt]; exact ⟨by linarith [hy'.1], by linarith [hy'.2]⟩
      have eU : e y ∈ closure (upSet f1) := closure_minimal (sd.trans subset_closure) isClosed_closure (img y yε)
      have eD : e y ∈ closure (downSet fg) := low y ⟨by linarith [hy'.1], hy'.2⟩
      exact ⟨mem_range_of_sides p1 eU (closure_mono Dg1 eD), mem_range_of_sides pg (closure_mono U1g eU) eD⟩
    exact ns1 (arc_shared (a := b.translate 0) (b := a.translate 1) pg p1 IG I1 Ec cd ei
      (fun t ht => (all t ht).2) (fun t ht => (all t ht).1))
  · have arc : ∃ c d : ℝ, c < d ∧ InjOn e (Icc c d) ∧ Icc c d ⊆ Icc J.force (J.force + η) := by
      by_cases hf : J.force < J.driver + 2 * π
      · refine ⟨J.force, min (J.driver + 2 * π) (J.force + η), lt_min hf (by linarith), ?_,
          Icc_subset_Icc le_rfl (min_le_right _ _)⟩
        refine (inj 0).mono (Icc_subset_Icc ?_ ?_)
        · simpa using j1
        · simp
      · have e0 : J.force = J.driver + 2 * π := le_antisymm j2 (not_lt.1 hf)
        refine ⟨J.force, J.force + η, by linarith, ?_, subset_rfl⟩
        refine (inj 1).mono (Icc_subset_Icc ?_ ?_)
        · push_cast; linarith
        · push_cast; linarith
    obtain ⟨c, d, cd, ei, sub'⟩ := arc
    have all : ∀ y ∈ Icc c d, e y ∈ range f0 ∧ e y ∈ range fg := by
      intro y hy
      have hy' := sub' hy
      have yε : |y - J.force| < ε := by
        rw [abs_lt]; exact ⟨by linarith [hy'.1], by linarith [hy'.2]⟩
      have eD : e y ∈ closure (downSet f0) := closure_minimal (sd.trans subset_closure) isClosed_closure (img y yε)
      have eU : e y ∈ closure (upSet fg) := high y ⟨hy'.1, by linarith [hy'.2]⟩
      exact ⟨mem_range_of_sides p0 (closure_mono Ug0 eU) eD, mem_range_of_sides pg eU (closure_mono D0g eD)⟩
    exact ns0 (arc_shared (a := a.translate 0) (b := b.translate 0) p0 pg I0 IG Ec cd ei
      (fun t ht => (all t ht).1) (fun t ht => (all t ht).2))

theorem forceOnPiece_of_side (hs : XSide) : ForceOnPiece := forceOnPiece_of hs forceRead

#print axioms forceRead

end IGBlueprint.Root79XCover
