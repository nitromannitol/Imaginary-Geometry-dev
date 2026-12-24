import tail.Lift
import IGBlueprint.Lib.N17_2

/-!
# The force mark and the rest of line 2: `XCover` for a finite ordering line, from three statements of plane topology

`PassForce`: line 2 passes through the point for which the new force mark stands, and before that it has not entered the
region of the grown cut.
`StaysImage`: from then on it stays in the closure of the image of the new strip.
`ForceOnPiece`: if that point lies on a translate of the grown piece, only the force mark of the set is read there.
`passForce_of`: the point is the old force mark unless it lies on a translate of the grown piece (`force_point`), so
`PassForceOnPiece` is all of `PassForce` which is left.
`forceOnPiece_of`: with `XSide`, the statement `ForceRead` (no line 2 in its conclusion) gives `ForceOnPiece`.

The line which orders line 2 is taken finite (it does not pass through the point at infinity), as every graph line is.
`tail_at` is the start of the rest of line 2 and its lift, for one such line.
-/

set_option autoImplicit false

noncomputable section
namespace IGBlueprint.Root79XCover

open IGBlueprint AnnularCut IGBlueprint.QGrow IGBlueprint.Root79Transport IGBlueprint.Root79Line2 IGBlueprint.Root79Tail
open Set Filter Topology Complex Metric IGBlueprint.Lib.N79_1RingEdge IGBlueprint.Lib.N29_1
open scoped Real Classical

/-- A line which does not pass through the point at infinity. -/
def LineFinite (B : Curve) : Prop := ∀ t ∈ Icc (0 : ℝ) 1, B.run t = pt (value (B.run t))

/-- Line 2 passes through the point for which the force mark of `J` stands, and before that it is not in the region of `J`. -/
def PassForce : Prop :=
  ∀ (I J : AnnularCut) (A B G : Curve) (T : ℝ) (Φ Φc : ℂ → ℂ), Grown I J A T Φ → Closes I J Φ Φc → Second I A G →
    A.Prefix B → I.ordered (B, G) → LineFinite B → ∃ T₀ ∈ Ico (0 : ℝ) 1, G.run T₀ = pt (Φc (J.force * Complex.I)) ∧
      ∀ t ∈ Ico (0 : ℝ) T₀, I.logPoint (value (G.run t)) ∉ J.region

/-- After that point line 2 stays in the closure of the image of the new strip. -/
def StaysImage : Prop :=
  ∀ (I J : AnnularCut) (A B G : Curve) (T : ℝ) (Φ Φc : ℂ → ℂ), Grown I J A T Φ → Closes I J Φ Φc → Second I A G →
    A.Prefix B → I.ordered (B, G) → LineFinite B → ∀ T₀ ∈ Ico (0 : ℝ) 1, G.run T₀ = pt (Φc (J.force * Complex.I)) →
      ∀ t ∈ Icc T₀ 1, value (G.run t) ∈ closure (Φ '' J.openStrip)

/-- If the point of the force mark lies on a translate of the grown piece, only the force mark of `Xset` is read there. -/
def ForceOnPiece : Prop :=
  ∀ (I J : AnnularCut) (A B G : Curve) (T : ℝ) (Φ Φc : ℂ → ℂ), Grown I J A T Φ → Closes I J Φ Φc → Second I A G →
    A.Prefix B → I.ordered (B, G) → LineFinite B → ∀ w ∈ Xset I J Φ B, Φc w = Φc (J.force * Complex.I) →
      (∃ n : ℤ, ∃ u ∈ Icc (0 : ℝ) 1, value ((A.part 0 T).run u) + n * τ = Φc (J.force * Complex.I)) →
      w = J.force * Complex.I

/-- `XCover` for a finite ordering line. -/
def XCoverFin : Prop :=
  ∀ (I J : AnnularCut) (A B G : Curve) (T : ℝ) (Φ Φc : ℂ → ℂ), Grown I J A T Φ → Closes I J Φ Φc → Second I A G →
    A.Prefix B → I.ordered (B, G) → LineFinite B →
    (J.force : ℂ) * Complex.I ∈ Xset I J Φ B ∧
    ∃ T₀ ∈ Ico (0 : ℝ) 1, G.run T₀ = pt (Φc (J.force * Complex.I)) ∧
      ∀ t ∈ Icc T₀ 1, ∃ w ∈ Xset I J Φ B, G.run t = pt (Φc w)

/-- A point of `Xset` which is read at the point of the force mark is the force mark. -/
theorem forceOnce (h : ForceOnPiece) {I J : AnnularCut} {A B G : Curve} {T : ℝ} {Φ Φc : ℂ → ℂ} (g : Grown I J A T Φ)
    (hc : Closes I J Φ Φc) (hsec : Second I A G) (hB : A.Prefix B) (ho : I.ordered (B, G)) (hf : LineFinite B)
    {w : ℂ} (hw : w ∈ Xset I J Φ B) (e : Φc w = Φc (J.force * Complex.I)) : w = J.force * Complex.I := by
  by_cases hline : ∃ n : ℤ, ∃ u ∈ Icc (0 : ℝ) 1, value ((A.part 0 T).run u) + n * τ = Φc (J.force * Complex.I)
  · exact h I J A B G T Φ Φc g hc hsec hB ho hf w hw e hline
  have mJ : 0 < J.modulus := g.markJ.2.2.2.1
  have fre : ((J.force : ℂ) * Complex.I).re = 0 := by simp
  have fm : (J.force : ℂ) * Complex.I ∈ closedStrip J.modulus := by
    show ((J.force : ℂ) * Complex.I).re ∈ Icc 0 J.modulus
    rw [fre]; exact ⟨le_rfl, mJ.le⟩
  have flt : (Φc (J.force * Complex.I)).re < I.modulus :=
    lt_of_le_of_ne (hc.maps _ fm).2 fun h' => mJ.ne (fre.symm.trans ((hc.edge _ fm).2 h'))
  have w0 : w.re = 0 := by
    rcases hw.1.2.lt_or_eq with h2 | h2
    · rcases hw.1.1.lt_or_eq with h1 | h1
      · have wo : w ∈ J.openStrip := ⟨h1, h2⟩
        exact (base_notimg g hc J.force ⟨w, wo, (hc.eq wo).symm.trans e⟩).elim
      · exact h1.symm
    · exact absurd (e ▸ (hc.edge w hw.1).1 h2) flt.ne
  have ax : ((w.im : ℝ) : ℂ) * Complex.I = w := by
    apply Complex.ext <;> simp [w0]
  have : w.im = J.force :=
    (base_inj g hc).2 _ _ (by rw [ax]; exact e) fun n u hu h' => hline ⟨n, u, hu, by rw [← e, ← ax]; exact h'⟩
  rw [← ax, this]

/-- A traversal is not changed by an increasing change of its clock. -/
theorem ofFun_reparam {F F' : ℝ → Sph} (hF : Continuous F) (hF' : Continuous F') (e : unitInterval ≃o unitInterval)
    (h : ∀ u : unitInterval, F' u = F (e u)) : Curve.ofFun F' = Curve.ofFun F := by
  let p : RawCurve := ⟨fun u => F u, hF.comp continuous_subtype_val⟩
  let q : RawCurve := ⟨fun u => F' u, hF'.comp continuous_subtype_val⟩
  have hp : Curve.ofFun F = Curve.ofRaw p := IGBlueprint.Lib.N1_2.ofFun_eq_ofRaw fun _ => rfl
  have hq : Curve.ofFun F' = Curve.ofRaw q := IGBlueprint.Lib.N1_2.ofFun_eq_ofRaw fun _ => rfl
  rw [hp, hq]
  apply Quot.sound
  show matchCost q p = 0
  have mem : (0 : ℝ) ∈ {r | ∃ e : unitInterval ≃o unitInterval, r = sSup (range fun u => sdist (q u) (p (e u)))} := by
    refine ⟨e, ?_⟩
    have : (fun u => sdist (q u) (p (e u))) = fun _ => (0 : ℝ) := by
      funext u
      show sdist (F' u) (F (e u)) = 0
      rw [h u]
      exact IGBlueprint.Lib.CurveBorel.sdist_self _
    rw [this, range_const, csSup_singleton]
  have nn : ∀ r ∈ {r | ∃ e : unitInterval ≃o unitInterval, r = sSup (range fun u => sdist (q u) (p (e u)))}, 0 ≤ r := by
    rintro r ⟨e', rfl⟩
    exact Real.sSup_nonneg (by rintro x ⟨u, rfl⟩; exact IGBlueprint.Lib.sdist_nonneg _ _)
  exact le_antisymm (csInf_le ⟨0, nn⟩ mem) (le_csInf ⟨0, mem⟩ nn)

/-- A continuous injective piece inside a proper line is a piece of that line. -/
theorem piece_on_line {f g : ℝ → ℂ} (hf : ProperLine f) {s u : ℝ} (hsu : s < u) (hg : Continuous g)
    (gi : InjOn g (Icc s u)) (hr : ∀ t ∈ Icc s u, g t ∈ range f) :
    ∃ σ τ : ℝ, σ ≠ τ ∧ f σ = g s ∧ f τ = g u ∧ (Curve.ofFun fun x => pt (g (s + (u - s) * x))) =
      Curve.ofFun fun x => pt (f (σ + (τ - σ) * x)) := by
  set h : ℝ → ℝ := fun t => Function.invFun f (g t) with hh
  have fh : ∀ t ∈ Icc s u, f (h t) = g t := fun t ht => Function.invFun_eq (hr t ht)
  obtain ⟨Ma, hMa⟩ := (isCompact_Icc (a := s) (b := u)).exists_bound_of_continuousOn
    (Complex.continuous_re.comp hg).continuousOn
  set S : Set ℝ := {x | (f x).re ∈ Icc (-Ma) Ma} with hS
  have Sc : IsCompact S := hf.isCompact_pre _ _
  have hS' : ∀ t ∈ Icc s u, h t ∈ S := by
    intro t ht
    show (f (h t)).re ∈ Icc (-Ma) Ma
    rw [fh t ht]
    exact abs_le.1 (hMa t ht)
  have hc : ContinuousOn h (Icc s u) := by
    rw [continuousOn_iff_isClosed]
    intro C hC
    refine ⟨g ⁻¹' (f '' (S ∩ C)), ((Sc.inter_right hC).image hf.cont).isClosed.preimage hg, ?_⟩
    ext t
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h t, ⟨hS' t h2, h1⟩, fh t h2⟩, h2⟩
    · rintro ⟨⟨x, hx, e⟩, h2⟩
      have : x = h t := hf.inj (e.trans (fh t h2).symm)
      refine ⟨?_, h2⟩
      show h t ∈ C
      rw [← this]
      exact hx.2
  have hi : InjOn h (Icc s u) := fun a ha b hb e => gi ha hb (by rw [← fh a ha, ← fh b hb, e])
  set σ := h s with hσ
  set τ := h u with hτ
  have sI : s ∈ Icc s u := left_mem_Icc.2 hsu.le
  have uI : u ∈ Icc s u := right_mem_Icc.2 hsu.le
  have στ : σ ≠ τ := fun e => hsu.ne (hi sI uI e)
  have d0 : τ - σ ≠ 0 := sub_ne_zero.2 στ.symm
  set L : ℝ → ℝ := fun x => s + (u - s) * x with hL
  have Lmem : ∀ x : unitInterval, L x ∈ Icc s u := by
    intro x
    have x0 := x.2.1
    have x1 := x.2.2
    have us : 0 < u - s := sub_pos.2 hsu
    refine ⟨?_, ?_⟩
    · show s ≤ s + (u - s) * (x : ℝ)
      nlinarith
    · show s + (u - s) * (x : ℝ) ≤ u
      nlinarith
  have Lm : StrictMono fun x : unitInterval => L x := fun a b ab => by
    have : (a : ℝ) < b := ab
    show s + (u - s) * (a : ℝ) < s + (u - s) * (b : ℝ)
    nlinarith
  set k : unitInterval → ℝ := fun x => (h (L x) - σ) / (τ - σ) with hk
  have L0 : L ((0 : unitInterval) : ℝ) = s := by simp [hL]
  have L1 : L ((1 : unitInterval) : ℝ) = u := by simp [hL]
  have k0 : k 0 = 0 := by simp only [hk, L0, ← hσ, sub_self, zero_div]
  have k1 : k 1 = 1 := by simp only [hk, L1, ← hτ]; exact div_self d0
  have km : StrictMono k := by
    rcases hc.strictMonoOn_of_injOn_Icc' hsu.le hi with m | m
    · have pos : 0 < τ - σ := sub_pos.2 (m sI uI hsu)
      intro a b ab
      have := m (Lmem a) (Lmem b) (Lm ab)
      exact div_lt_div_of_pos_right (by linarith) pos
    · have neg : τ - σ < 0 := sub_neg.2 (m sI uI hsu)
      intro a b ab
      have := m (Lmem a) (Lmem b) (Lm ab)
      exact div_lt_div_of_neg_of_lt neg (by linarith)
  have kc : Continuous k := by
    have : Continuous fun x : unitInterval => h (L x) :=
      hc.comp_continuous (continuous_const.add (continuous_const.mul continuous_subtype_val)) Lmem
    exact (this.sub continuous_const).div_const _
  have kI : ∀ x, k x ∈ unitInterval := fun x =>
    ⟨k0 ▸ km.monotone (show (0 : unitInterval) ≤ x from x.2.1),
      k1 ▸ km.monotone (show x ≤ (1 : unitInterval) from x.2.2)⟩
  let K : unitInterval → unitInterval := fun x => ⟨k x, kI x⟩
  have Ks : Function.Surjective K := by
    intro y
    have : (y : ℝ) ∈ Icc (k 0) (k 1) := by rw [k0, k1]; exact y.2
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc (show (0 : unitInterval) ≤ 1 from zero_le_one) kc.continuousOn this
    exact ⟨x, Subtype.ext hx⟩
  let e : unitInterval ≃o unitInterval := StrictMono.orderIsoOfSurjective K (fun a b ab => km ab) Ks
  refine ⟨σ, τ, στ, fh s sI, fh u uI, ?_⟩
  refine ofFun_reparam (F := fun x => pt (f (σ + (τ - σ) * x))) (F' := fun x => pt (g (s + (u - s) * x))) ?_ ?_ e ?_
  · exact OnePoint.continuous_coe.comp (hf.cont.comp (by fun_prop))
  · exact OnePoint.continuous_coe.comp (hg.comp (by fun_prop))
  · intro x
    show pt (g (L x)) = pt (f (σ + (τ - σ) * k x))
    have : σ + (τ - σ) * k x = h (L x) := by
      simp only [hk]; rw [mul_div_cancel₀ _ d0]; ring
    rw [this, fh _ (Lmem x)]

/-- The extended line of line 1 is a proper line. -/
theorem properLine_ext {I : AnnularCut} {B : Curve} (hI : I.marked) (simple : B.Simple) (start : B.start = I.start false)
    (finish : B.finish ∈ I.oneEdge) (trace : B.trace ⊆ closure I.strip)
    (fin : ∀ t ∈ Icc (0 : ℝ) 1, B.run t = pt (value (B.run t))) : ProperLine (I.extendedLine B).pos := by
  have mI : 0 < I.modulus := hI.2.2.2.1
  set v : ℝ → ℂ := fun t => value (B.run t) with hv
  have v0 : value B.start = v 0 := rfl
  have v1 : value B.finish = v 1 := rfl
  have vs : (v 0).re = 0 := by
    show (value B.start).re = 0
    rw [start]
    show (((I.driver : ℂ) * Complex.I)).re = 0
    simp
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

/-- A point of the closure of the upper side which is not on the line is on the upper side. -/
theorem mem_up {f : ℝ → ℂ} (hf : ProperLine f) {z : ℂ} (h : z ∈ closure (upSet f)) (hz : z ∉ range f) :
    z ∈ upSet f := by
  obtain ⟨-, hD, hdisj, hcov, -⟩ := hf.sides
  rcases (hcov.symm ▸ hz : z ∈ upSet f ∪ downSet f) with h1 | h1
  · exact h1
  · obtain ⟨x, hx1, hx2⟩ := mem_closure_iff.1 h _ hD h1
    exact (disjoint_left.1 hdisj hx2 hx1).elim

theorem mem_down {f : ℝ → ℂ} (hf : ProperLine f) {z : ℂ} (h : z ∈ closure (downSet f)) (hz : z ∉ range f) :
    z ∈ downSet f := by
  obtain ⟨hU, -, hdisj, hcov, -⟩ := hf.sides
  rcases (hcov.symm ▸ hz : z ∈ upSet f ∪ downSet f) with h1 | h1
  · obtain ⟨x, hx1, hx2⟩ := mem_closure_iff.1 h _ hU h1
    exact (disjoint_left.1 hdisj hx1 hx2).elim
  · exact h1

/-- The point of the force mark of `J` is the old force mark, or it lies on a translate of the grown piece: it is on both
arms of the inner edge. -/
theorem force_point {I J : AnnularCut} {A : Curve} {T : ℝ} {Φ Φc : ℂ → ℂ} (g : Grown I J A T Φ) (hc : Closes I J Φ Φc) :
    Φc (J.force * Complex.I) = I.force * Complex.I ∨
      ∃ n : ℤ, ∃ u ∈ Icc (0 : ℝ) 1, value ((A.part 0 T).run u) + n * τ = Φc (J.force * Complex.I) := by
  have hI := g.markI
  have hJ := g.markJ
  obtain ⟨-, -, hpt, -, -, -, hBstart, -, -, -⟩ := line_facts I J A T hI g.line g.time g.stub
  set B := A.part 0 T with hB
  set α : ℝ → ℂ := fun u => value (B.run u) with hα
  have hdf : I.driver ≤ I.force := by
    have := hI.2.2.2.2.2.2.1.1
    linarith
  have hfd : I.force ≤ I.driver + fullTurn := by
    have := hI.2.2.2.2.2.2.1.2
    linarith
  have hBS : ∀ p ∈ B.trace, ∃ z, p = pt z := by
    rintro p ⟨u, hu, rfl⟩
    exact ⟨_, hpt u hu⟩
  have hval : ∀ z : ℂ, pt z ∈ B.trace → ∃ u ∈ Icc (0 : ℝ) 1, z = α u := by
    rintro z ⟨u, hu, e⟩
    refine ⟨u, hu, ?_⟩
    show z = value (B.run u)
    rw [e]; rfl
  have arm1 : ∀ z : ℂ, pt z ∈ (I.pieces B true).1.trace →
      (∃ s ∈ Icc I.driver I.force, z = s * Complex.I) ∨ ∃ u ∈ Icc (0 : ℝ) 1, z = α u := by
    intro z hz
    obtain ⟨htl, hfl⟩ := edge_line I.force I.driver
    have hj : ((linePiece I.force I.driver).map (atInfinity (fun z => z * Complex.I))).finish = B.start := by
      rw [hfl, hBstart]
    have e : (I.pieces B true).1.trace
        = ((linePiece I.force I.driver).map (atInfinity (fun z => z * Complex.I))).trace ∪ B.trace :=
      IGBlueprint.Lib.N42_1JoinGeometry.trace_join hj
    rw [e] at hz
    rcases hz with hz | hz
    · obtain ⟨_, ⟨s, hs', rfl⟩, e'⟩ := htl hz
      rw [uIcc_of_ge hdf] at hs'
      exact Or.inl ⟨s, hs', (OnePoint.coe_injective e').symm⟩
    · exact Or.inr (hval z hz)
  have arm2 : ∀ z : ℂ, pt z ∈ (I.pieces B true).2.trace →
      (∃ s ∈ Icc I.force (I.driver + 2 * Real.pi), z = s * Complex.I) ∨ ∃ u ∈ Icc (0 : ℝ) 1, z = α u + τ := by
    intro z hz
    obtain ⟨htl, hfl⟩ := edge_line I.force (I.driver + fullTurn)
    have hdc : ContinuousOn (atInfinity (deck 1)) B.trace :=
      contOn_atInf (f := deck 1) (continuous_id.add continuous_const) hBS
    have hdk : ∀ w : ℂ, deck 1 w = w + τ := by
      intro w
      simp [deck, fullTurn, τ]
    have hj : ((linePiece I.force (I.driver + fullTurn)).map (atInfinity (fun z => z * Complex.I))).finish
        = (AnnularCut.liftShift B 1).start := by
      rw [hfl]
      show _ = (B.map (atInfinity (deck 1))).start
      rw [IGBlueprint.Lib.N27_4.start_map_eq (IGBlueprint.Lib.N27_3Fin.isCompact_trace B) subset_rfl hdc, hBstart]
      show _ = pt (deck 1 (I.driver * Complex.I))
      rw [hdk]
      congr 1
      simp [fullTurn, τ]
      ring
    have e : (I.pieces B true).2.trace
        = ((linePiece I.force (I.driver + fullTurn)).map (atInfinity (fun z => z * Complex.I))).trace
          ∪ (AnnularCut.liftShift B 1).trace :=
      IGBlueprint.Lib.N42_1JoinGeometry.trace_join hj
    rw [e] at hz
    rcases hz with hz | hz
    · obtain ⟨_, ⟨s, hs', rfl⟩, e'⟩ := htl hz
      rw [uIcc_of_le hfd] at hs'
      exact Or.inl ⟨s, hs', (OnePoint.coe_injective e').symm⟩
    · have e2 : (AnnularCut.liftShift B 1).trace = atInfinity (deck 1) '' B.trace := trace_map' B _ hdc
      rw [e2] at hz
      obtain ⟨p, hp, e'⟩ := hz
      obtain ⟨w, rfl⟩ := hBS p hp
      obtain ⟨u, hu, e3⟩ := hval w hp
      have : deck 1 w = z := OnePoint.coe_injective e'
      exact Or.inr ⟨u, hu, by rw [← this, hdk, e3]⟩
  -- the force mark of `J` is on both arms
  have mJ : 0 < J.modulus := hJ.2.2.2.1
  set x : ℂ := (J.force : ℂ) * Complex.I with hx
  have xm : x ∈ closedStrip J.modulus := by
    show x.re ∈ Icc 0 J.modulus
    have : x.re = 0 := by simp [hx]
    rw [this]; exact ⟨le_rfl, mJ.le⟩
  have ne : (𝓝[J.openStrip] x).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 (Metric.mem_closure_iff.2 fun ε ε0 => ?_)
    set e : ℝ := min (ε / 2) (J.modulus / 2) with he
    have e0 : 0 < e := lt_min (by linarith) (by linarith)
    have e1 : e ≤ ε / 2 := min_le_left _ _
    have e2 : e ≤ J.modulus / 2 := min_le_right _ _
    refine ⟨x + (e : ℂ), ?_, ?_⟩
    · show (x + (e : ℂ)).re ∈ Ioo 0 J.modulus
      have : (x + (e : ℂ)).re = e := by simp [hx]
      rw [this]; exact ⟨e0, by linarith⟩
    · rw [dist_self_add_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos e0]
      linarith
  have lim := closes_lim hc xm
  have j0 : J.driver ≤ J.force := by
    have := hJ.2.2.2.2.2.2.1.1
    linarith
  have j1 : J.force ≤ J.driver + fullTurn := by
    have := hJ.2.2.2.2.2.2.1.2
    linarith
  obtain ⟨-, -, -, -, h1, h2⟩ := g.reads
  obtain ⟨z1, m1, t1⟩ := h1 J.force ⟨j0, le_rfl⟩
  obtain ⟨z2, m2, t2⟩ := h2 J.force ⟨le_rfl, j1⟩
  have q1 : z1 = Φc x := tendsto_nhds_unique t1 lim
  have q2 : z2 = Φc x := tendsto_nhds_unique t2 lim
  rw [q1] at m1
  rw [q2] at m2
  rcases arm1 _ m1 with ⟨s, hs', es⟩ | ⟨u, hu, eu⟩
  · rcases arm2 _ m2 with ⟨s', hs'', es'⟩ | ⟨u, hu, eu⟩
    · have : s = s' := by
        have := congrArg Complex.im (es.symm.trans es')
        simpa using this
      have : s = I.force := le_antisymm hs'.2 (this ▸ hs''.1)
      exact Or.inl (by rw [es, this])
    · exact Or.inr ⟨1, u, hu, by rw [eu]; simp [α]⟩
  · exact Or.inr ⟨0, u, hu, by rw [eu]; simp [α]⟩

/-- `PassForce`, asked only where the point of the force mark lies on a translate of the grown piece. -/
def PassForceOnPiece : Prop :=
  ∀ (I J : AnnularCut) (A B G : Curve) (T : ℝ) (Φ Φc : ℂ → ℂ), Grown I J A T Φ → Closes I J Φ Φc → Second I A G →
    A.Prefix B → I.ordered (B, G) → LineFinite B →
    (∃ n : ℤ, ∃ u ∈ Icc (0 : ℝ) 1, value ((A.part 0 T).run u) + n * τ = Φc (J.force * Complex.I)) →
      ∃ T₀ ∈ Ico (0 : ℝ) 1, G.run T₀ = pt (Φc (J.force * Complex.I)) ∧
        ∀ t ∈ Ico (0 : ℝ) T₀, I.logPoint (value (G.run t)) ∉ J.region

/-- Away from the grown piece line 2 starts at the point of the force mark. -/
theorem passForce_of (h : PassForceOnPiece) : PassForce := by
  intro I J A B G T Φ Φc g hc hsec hB ho hf
  by_cases hline : ∃ n : ℤ, ∃ u ∈ Icc (0 : ℝ) 1, value ((A.part 0 T).run u) + n * τ = Φc (J.force * Complex.I)
  · exact h I J A B G T Φ Φc g hc hsec hB ho hf hline
  have e : Φc (J.force * Complex.I) = I.force * Complex.I := (force_point g hc).resolve_right hline
  refine ⟨0, ⟨le_rfl, zero_lt_one⟩, ?_, fun t ht => absurd ht.1 (not_le.2 ht.2)⟩
  rw [e]
  exact hsec.start

/-- Where the point of the force mark lies on a translate of the grown piece, the force mark is still in `Xset`: it is a
limit of points which are read between line `B` and its translate. -/
def ForceRead : Prop :=
  ∀ (I J : AnnularCut) (A B G : Curve) (T : ℝ) (Φ Φc : ℂ → ℂ), Grown I J A T Φ → Closes I J Φ Φc → Second I A G →
    A.Prefix B → I.ordered (B, G) → LineFinite B →
    (∃ n : ℤ, ∃ u ∈ Icc (0 : ℝ) 1, value ((A.part 0 T).run u) + n * τ = Φc (J.force * Complex.I)) →
      (J.force : ℂ) * Complex.I ∈ Xset I J Φ B

/-- `ForceOnPiece` from `XSide`: `Φc` is injective on `Xset`, so it is enough that the force mark is there. -/
theorem forceOnPiece_of (hs : XSide) (hr : ForceRead) : ForceOnPiece := by
  intro I J A B G T Φ Φc g hc hsec hB ho hf w hw e hline
  exact injX hs g hc hB ho hw (hr I J A B G T Φ Φc g hc hsec hB ho hf hline) e

/-- **`XCover` for a finite ordering line, from the three statements of plane topology.** -/
theorem xcoverFin_of (h1 : PassForce) (h2 : StaysImage) (h3 : ForceOnPiece) : XCoverFin := by
  intro I J A B G T Φ Φc g hc hsec hB ho hfin
  obtain ⟨T₀, hT₀, e0, -⟩ := h1 I J A B G T Φ Φc g hc hsec hB ho hfin
  have hstay := h2 I J A B G T Φ Φc g hc hsec hB ho hfin T₀ hT₀ e0
  have mI : 0 < I.modulus := g.markI.2.2.2.1
  have mJ : 0 < J.modulus := g.markJ.2.2.2.1
  set X := Xset I J Φ B with hX
  -- line 2 in the finite plane
  have gfin : ∀ t ∈ Icc (0 : ℝ) 1, G.run t = pt (value (G.run t)) := by
    intro t ht
    rcases hsec.trace ⟨t, ht, rfl⟩ with (⟨z, -, e⟩ | ⟨z, -, e⟩) | ⟨z, -, e⟩ <;>
      (rw [← e]; rfl)
  set v : ℝ → ℂ := fun t => value (G.run t) with hv
  have vc : ContinuousOn v (Icc 0 1) := by
    intro t ht
    refine (OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff).2 ?_
    have gt : Tendsto G.run (𝓝[Icc 0 1] t) (𝓝 (G.run t)) :=
      ((IGBlueprint.Lib.N17_2Window.continuous_run G).tendsto t).mono_left nhdsWithin_le_nhds
    rw [gfin t ht] at gt
    exact gt.congr' (eventually_mem_nhdsWithin.mono fun s hs => gfin s hs)
  have vi : InjOn v (Icc 0 1) := by
    intro a ha b hb e
    exact hsec.simple ha hb (by rw [gfin a ha, gfin b hb]; exact congrArg pt e)
  set w : ℝ → ℂ := fun t => v (projIcc 0 1 zero_le_one t) with hw
  have wc : Continuous w := (vc.comp_continuous continuous_subtype_val fun x => x.2).comp continuous_projIcc
  have wI : ∀ t ∈ Icc (0 : ℝ) 1, w t = v t := fun t ht => by
    show v (projIcc 0 1 zero_le_one t) = v t
    rw [projIcc_of_mem zero_le_one ht]
  -- the two lines
  have pa : ProperLine (I.extendedLine B).pos := by
    have hb := ho.1 false
    simp only [Bool.false_eq_true, if_false] at hb
    exact properLine_ext g.markI hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hfin
  set a := I.extendedLine B with ha
  set b := I.extendedLine G with hbd
  set f0 : ℝ → ℂ := (a.translate 0).pos with hf0
  set f1 : ℝ → ℂ := (a.translate 1).pos with hf1
  have p0 : ProperLine f0 := IGBlueprint.Lib.N29_2.properLine_deck pa 0
  have p1 : ProperLine f1 := IGBlueprint.Lib.N29_2.properLine_deck pa 1
  have ord := ho.2.2 0
  simp only [zero_add] at ord
  obtain ⟨low0, low1, ns0, ns1⟩ := ord
  have bv : ∀ t ∈ Icc (0 : ℝ) 1, (b.translate 0).pos t = v t := by
    intro t ht
    show deck 0 (b.pos t) = v t
    have : b.pos t = v t := by
      show (if t < 0 then value G.start + t else if t ≤ 1 then value (G.run t) else value G.finish + (t - 1 : ℝ)) = _
      rw [if_neg (not_lt.2 ht.1), if_pos ht.2]
    rw [this]
    simp [deck]
  have f00 : f0 = a.pos := by
    funext t
    show deck 0 (a.pos t) = a.pos t
    simp [deck]
  have eq0' : ∀ s u : ℝ, (∀ x : unitInterval, s + (u - s) * (x : ℝ) ∈ Icc (0 : ℝ) 1) → (b.translate 0).piece s u =
      Curve.ofFun fun x => pt (w (s + (u - s) * x)) := by
    intro s u m
    refine IGBlueprint.Lib.N17_2Chart.ofFun_congr fun x => ?_
    rw [bv _ (m x), wI _ (m x)]
  have eq0 : ∀ s u : ℝ, 0 ≤ s → u ≤ 1 → s ≤ u → (b.translate 0).piece s u =
      Curve.ofFun fun x => pt (w (s + (u - s) * x)) := by
    intro s u s0 u1 su
    refine eq0' s u fun x => ?_
    have x0 := x.2.1
    have x1 := x.2.2
    exact ⟨by nlinarith, by nlinarith⟩
  -- no arc of line 2 on either line
  have noarc : ∀ s u : ℝ, 0 ≤ s → s < u → u ≤ 1 → ¬ ∀ t ∈ Icc s u, v t ∈ range f0 ∨ v t ∈ range f1 := by
    intro s u s0 su u1 hall
    have one : ∀ s u : ℝ, 0 ≤ s → s < u → u ≤ 1 → ∀ f : ℝ → ℂ, ProperLine f → (∀ t ∈ Icc s u, v t ∈ range f) →
        ∃ σ τ : ℝ, σ ≠ τ ∧ f σ = v s ∧ f τ = v u ∧
          (b.translate 0).piece s u = Curve.ofFun fun x => pt (f (σ + (τ - σ) * x)) := by
      intro s u s0 su u1 f pf hr
      have sub : Icc s u ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc s0 u1
      obtain ⟨σ, τ, στ, es, eu, e⟩ := piece_on_line pf su wc
        (fun x hx y hy e => vi (sub hx) (sub hy) (by rw [← wI x (sub hx), ← wI y (sub hy)]; exact e))
        (fun t ht => by rw [wI t (sub ht)]; exact hr t ht)
      have sI : s ∈ Icc s u := left_mem_Icc.2 su.le
      have uI : u ∈ Icc s u := right_mem_Icc.2 su.le
      exact ⟨σ, τ, στ, es.trans (wI s (sub sI)), eu.trans (wI u (sub uI)), (eq0 s u s0 u1 su.le).trans e⟩
    have I0 : (a.translate 0).I = univ := rfl
    have I1 : (a.translate 1).I = univ := rfl
    have IB : (b.translate 0).I = univ := rfl
    have on0 : ∀ s u : ℝ, 0 ≤ s → s < u → u ≤ 1 → (∀ t ∈ Icc s u, v t ∈ range f0) → False := by
      intro s u s0 su u1 hr
      obtain ⟨σ, τ, στ, es, eu, e⟩ := one s u s0 su u1 f0 p0 hr
      apply ns0
      rcases στ.lt_or_gt with h | h
      · exact ⟨σ, I0 ▸ mem_univ _, τ, I0 ▸ mem_univ _, s, IB ▸ mem_univ _, u, IB ▸ mem_univ _, h, su.ne, e.symm⟩
      · refine ⟨τ, I0 ▸ mem_univ _, σ, I0 ▸ mem_univ _, u, IB ▸ mem_univ _, s, IB ▸ mem_univ _, h, su.ne', ?_⟩
        have sub : Icc s u ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc s0 u1
        have m : ∀ x : unitInterval, s + u - (s + (u - s) * (x : ℝ)) ∈ Icc s u := by
          intro x
          have x0 := x.2.1
          have x1 := x.2.2
          exact ⟨by nlinarith, by nlinarith⟩
        have rc : Continuous fun t => w (s + u - t) := wc.comp (continuous_const.sub continuous_id)
        have rm : ∀ t ∈ Icc s u, s + u - t ∈ Icc s u := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
        obtain ⟨σ', τ', -, es', eu', e'⟩ := piece_on_line (g := fun t => w (s + u - t)) p0 su rc
          (fun x hx y hy e => by
            have h1 := sub (rm x hx)
            have h2 := sub (rm y hy)
            have := vi h1 h2 (by rw [← wI _ h1, ← wI _ h2]; exact e)
            linarith)
          (fun t ht => by rw [wI _ (sub (rm t ht))]; exact hr _ (rm t ht))
        have h1 : σ' = τ := p0.inj (by
          rw [es', eu, show s + u - s = u by ring, wI u (sub (right_mem_Icc.2 su.le))])
        have h2 : τ' = σ := p0.inj (by
          rw [eu', es, show s + u - u = s by ring, wI s (sub (left_mem_Icc.2 su.le))])
        rw [h1, h2] at e'
        refine e'.symm.trans ?_
        refine IGBlueprint.Lib.N17_2Chart.ofFun_congr (fun x => ?_) |>.trans
          (eq0' u s ?_).symm
        · show pt (w (s + u - (s + (u - s) * (x : ℝ)))) = pt (w (u + (s - u) * (x : ℝ)))
          congr 2; ring
        · intro x
          have x0 := x.2.1
          have x1 := x.2.2
          exact ⟨by nlinarith, by nlinarith⟩
    have on1 : ∀ s u : ℝ, 0 ≤ s → s < u → u ≤ 1 → (∀ t ∈ Icc s u, v t ∈ range f1) → False := by
      intro s u s0 su u1 hr
      obtain ⟨σ, τ, στ, -, -, e⟩ := one s u s0 su u1 f1 p1 hr
      exact ns1 ⟨s, IB ▸ mem_univ _, u, IB ▸ mem_univ _, σ, I1 ▸ mem_univ _, τ, I1 ▸ mem_univ _, su, στ, e⟩
    by_cases h : ∀ t ∈ Icc s u, v t ∈ range f0
    · exact on0 s u s0 su u1 h
    push Not at h
    obtain ⟨t, ht, nt⟩ := h
    have sub : Icc s u ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc s0 u1
    have cl0 : IsClosed (range f0) := by
      obtain ⟨hU, hD, -, hcov, -⟩ := p0.sides
      rw [← isOpen_compl_iff, ← hcov]
      exact hU.union hD
    have : ∀ᶠ x in 𝓝[Icc s u] t, v x ∉ range f0 :=
      ((vc.mono sub) t ht).eventually (cl0.isOpen_compl.mem_nhds nt)
    obtain ⟨r, r0, hr⟩ := Metric.mem_nhdsWithin_iff.1 this
    set s' := max s (t - r / 2) with hs'
    set u' := min u (t + r / 2) with hu'
    have su' : s' < u' := by
      rcases ht with ⟨h1, h2⟩
      refine max_lt (lt_min su (by linarith)) (lt_min ?_ (by linarith))
      linarith
    refine on1 s' u' (s0.trans (le_max_left _ _)) su' ((min_le_left _ _).trans u1) fun x hx => ?_
    have xI : x ∈ Icc s u := ⟨(le_max_left _ _).trans hx.1, hx.2.trans (min_le_left _ _)⟩
    have near : x ∈ Metric.ball t r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h1 := (le_max_right _ _).trans hx.1
      have h2 := hx.2.trans (min_le_right _ _)
      exact ⟨by linarith, by linarith⟩
    exact (hall x xI).resolve_left (hr ⟨near, xI⟩)
  -- after the force mark line 2 is in the closure of the image between the lines
  set C : Set ℂ := closure (Φ '' J.openStrip ∩ between I B) with hC
  have btw : between I B = upSet f0 ∩ downSet f1 := by
    rw [f00]; rfl
  have inC : ∀ t ∈ Icc T₀ 1, v t ∈ C := by
    have good : ∀ t ∈ Icc T₀ 1, v t ∉ range f0 → v t ∉ range f1 → v t ∈ C := by
      intro t ht n0 n1
      have t01 : t ∈ Icc (0 : ℝ) 1 := ⟨hT₀.1.trans ht.1, ht.2⟩
      have m0 : v t ∈ upSet f0 := by
        refine mem_up p0 ?_ n0
        have := low0.2.2.2 ⟨t, bv t t01⟩
        exact this
      have m1 : v t ∈ downSet f1 := by
        refine mem_down p1 ?_ n1
        have := low1.2.2.1 ⟨t, bv t t01⟩
        exact this
      have op : IsOpen (between I B) := by
        rw [btw]; exact p0.sides.1.inter p1.sides.2.1
      have mb : v t ∈ between I B := by rw [btw]; exact ⟨m0, m1⟩
      have := op.inter_closure ⟨mb, hstay t ht⟩
      rw [hC, inter_comm]
      exact this
    intro t ht
    have dense : t ∈ closure {x ∈ Icc T₀ 1 | v x ∉ range f0 ∧ v x ∉ range f1} := by
      rw [Metric.mem_closure_iff]
      intro r r0
      set s' := max T₀ (t - r / 2) with hs'
      set u' := min 1 (t + r / 2) with hu'
      have su' : s' < u' := by
        rcases ht with ⟨h1, h2⟩
        refine max_lt (lt_min hT₀.2 (by linarith)) (lt_min ?_ (by linarith))
        linarith
      have := noarc s' u' (hT₀.1.trans (le_max_left _ _)) su' (min_le_left _ _)
      push Not at this
      obtain ⟨x, hx, n0, n1⟩ := this
      refine ⟨x, ⟨⟨(le_max_left _ _).trans hx.1, hx.2.trans (min_le_left _ _)⟩, n0, n1⟩, ?_⟩
      rw [Real.dist_eq, abs_lt]
      have h1 := (le_max_right _ _).trans hx.1
      have h2 := hx.2.trans (min_le_right _ _)
      exact ⟨by linarith, by linarith⟩
    have cont : ContinuousWithinAt v {x ∈ Icc T₀ 1 | v x ∉ range f0 ∧ v x ∉ range f1} t := by
      have t01 : t ∈ Icc (0 : ℝ) 1 := ⟨hT₀.1.trans ht.1, ht.2⟩
      exact (vc t t01).mono fun x hx => ⟨hT₀.1.trans hx.1.1, hx.1.2⟩
    have := cont.mem_closure dense (t := Φ '' J.openStrip ∩ between I B |> closure) fun x hx => good x hx.1 hx.2.1 hx.2.2
    rwa [closure_closure] at this
  -- the set `Φc '' X` is closed
  have Xc : IsClosed X :=
    (isClosed_Icc.preimage Complex.continuous_re).inter isClosed_closure
  obtain ⟨M, hM⟩ := hc.near
  have sub : J.openStrip ⊆ closedStrip J.modulus := fun z hz => ⟨hz.1.le, hz.2.le⟩
  have op : IsOpen (between I B) := by
    rw [btw]; exact p0.sides.1.inter p1.sides.2.1
  have CX : C ⊆ Φc '' X := by
    intro z hz
    set K : Set ℂ := X ∩ {x | |x.im| ≤ |z.im| + 1 + M} with hK
    have Kc : IsCompact K := by
      refine Metric.isCompact_of_isClosed_isBounded
        (Xc.inter (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const))
        (isBounded_iff_forall_norm_le.2 ⟨J.modulus + (|z.im| + 1 + M), fun x hx => ?_⟩)
      have re : |x.re| ≤ J.modulus := by
        rw [abs_of_nonneg hx.1.1.1]; exact hx.1.1.2
      exact (Complex.norm_le_abs_re_add_abs_im x).trans (add_le_add re hx.2)
    have im : IsClosed (Φc '' K) := (Kc.image_of_continuousOn (hc.cont.mono fun x hx => hx.1.1)).isClosed
    have : z ∈ closure (Φc '' K) := by
      rw [Metric.mem_closure_iff]
      intro r r0
      obtain ⟨y, ⟨⟨x, hx, rfl⟩, hyb⟩, hd⟩ := Metric.mem_closure_iff.1 hz (min r 1) (lt_min r0 one_pos)
      have xX : x ∈ X := by
        refine ⟨sub hx, subset_closure ⟨hx, ?_⟩⟩
        exact hyb
      have d1 : |(Φ x).im - z.im| ≤ 1 := by
        have h1 := Complex.abs_im_le_norm (Φ x - z)
        rw [Complex.sub_im] at h1
        rw [dist_comm, dist_eq_norm] at hd
        exact h1.trans (hd.le.trans (min_le_right _ _))
      have xK : x ∈ K := by
        refine ⟨xX, ?_⟩
        have h1 := hM x (sub hx)
        rw [hc.eq hx] at h1
        show |x.im| ≤ |z.im| + 1 + M
        have h2 := abs_sub_abs_le_abs_sub x.im (Φ x).im
        have h3 := abs_sub_abs_le_abs_sub (Φ x).im z.im
        rw [abs_sub_comm] at h1
        linarith
      exact ⟨Φ x, ⟨x, xK, hc.eq hx⟩, hd.trans_le (min_le_left _ _)⟩
    rw [im.closure_eq] at this
    obtain ⟨x, hx, e⟩ := this
    exact ⟨x, hx.1, e⟩
  have read : ∀ t ∈ Icc T₀ 1, ∃ x ∈ X, G.run t = pt (Φc x) := by
    intro t ht
    have t01 : t ∈ Icc (0 : ℝ) 1 := ⟨hT₀.1.trans ht.1, ht.2⟩
    obtain ⟨x, hx, e⟩ := CX (inC t ht)
    exact ⟨x, hx, by rw [gfin t t01, e]⟩
  refine ⟨?_, T₀, hT₀, e0, read⟩
  obtain ⟨x, hx, ex⟩ := read T₀ (left_mem_Icc.2 hT₀.2.le)
  have : Φc x = Φc (J.force * Complex.I) := OnePoint.coe_injective (ex.symm.trans e0)
  exact forceOnce h3 g hc hsec hB ho hfin hx this ▸ hx

/-- **The start of the rest of line 2 and its lift**, for one finite ordering line. -/
theorem tail_at (hs : XSide) (hx : XCoverFin) {I J : AnnularCut} {A B G : Curve} {T : ℝ} {Φ Φc : ℂ → ℂ}
    (g : Grown I J A T Φ) (h2 : Second I A G) (hc : Closes I J Φ Φc) (hB : A.Prefix B) (ho : I.ordered (B, G))
    (hfin : LineFinite B) :
    ∃ T₀ ∈ Ico (0 : ℝ) 1, G.run T₀ = pt (Φc (J.force * Complex.I)) ∧
      ∃ l : ℝ → ℂ, ContinuousOn l (Icc T₀ 1) ∧ l T₀ = J.force * Complex.I ∧
        ∀ t ∈ Icc T₀ 1, l t ∈ closedStrip J.modulus ∧ G.run t = pt (Φc (l t)) := by
  obtain ⟨hF, T₀, hT₀, e1, rest⟩ := hx I J A B G T Φ Φc g hc h2 hB ho hfin
  refine ⟨T₀, hT₀, e1, ?_⟩
  set X := Xset I J Φ B with hX
  have inj : InjOn Φc X := injX hs g hc hB ho
  set v : ℝ → ℂ := fun t => value (G.run t) with hv
  set l : ℝ → ℂ := fun t => Function.invFunOn Φc X (v t) with hl
  have at_ : ∀ t ∈ Icc T₀ 1, l t ∈ X ∧ Φc (l t) = v t ∧ G.run t = pt (Φc (l t)) := by
    intro t ht
    obtain ⟨w, hw, ew⟩ := rest t ht
    have vw : v t = Φc w := by show value (G.run t) = Φc w; rw [ew]; rfl
    have lw : l t = w := by
      show Function.invFunOn Φc X (v t) = w
      rw [vw]; exact inj.leftInvOn_invFunOn hw
    rw [lw]
    exact ⟨hw, vw.symm, ew⟩
  have l0 : l T₀ = J.force * Complex.I := by
    have vw : v T₀ = Φc (J.force * Complex.I) := by
      show value (G.run T₀) = _; rw [e1]; rfl
    show Function.invFunOn Φc X (v T₀) = _
    rw [vw]; exact inj.leftInvOn_invFunOn hF
  refine ⟨l, ?_, l0, fun t ht => ⟨(at_ t ht).1.1, (at_ t ht).2.2⟩⟩
  have vc : ContinuousOn v (Icc T₀ 1) := by
    intro t ht
    refine (OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff).2 ?_
    have gt : Tendsto G.run (𝓝[Icc T₀ 1] t) (𝓝 (G.run t)) :=
      ((IGBlueprint.Lib.N17_2Window.continuous_run G).tendsto t).mono_left nhdsWithin_le_nhds
    have e : ∀ s ∈ Icc T₀ 1, G.run s = pt (v s) := fun s hs => by
      rw [(at_ s hs).2.2, ← (at_ s hs).2.1]
    rw [e t ht] at gt
    exact gt.congr' (eventually_mem_nhdsWithin.mono fun s hs => e s hs)
  have Xc : IsClosed X :=
    (isClosed_Icc.preimage Complex.continuous_re).inter isClosed_closure
  obtain ⟨M, hM⟩ := hc.near
  intro t ht
  set C : Set ℂ := X ∩ {w | |w.im| ≤ |(v t).im| + 1 + M} with hC
  have Cc : IsCompact C := by
    refine Metric.isCompact_of_isClosed_isBounded
      (Xc.inter (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const))
      (isBounded_iff_forall_norm_le.2 ⟨J.modulus + (|(v t).im| + 1 + M), fun w hw => ?_⟩)
    have re : |w.re| ≤ J.modulus := by
      rw [abs_of_nonneg hw.1.1.1]; exact hw.1.1.2
    exact (Complex.norm_le_abs_re_add_abs_im w).trans (add_le_add re hw.2)
  refine Cc.tendsto_nhds_of_unique_mapClusterPt ?_ ?_
  · have near : ∀ᶠ s in 𝓝[Icc T₀ 1] t, |(v s).im - (v t).im| < 1 := by
      have := (Complex.continuous_im.tendsto (v t)).comp (vc t ht)
      exact (Metric.tendsto_nhds.1 this 1 one_pos).mono fun s hs => by rwa [Real.dist_eq] at hs
    filter_upwards [near, self_mem_nhdsWithin] with s hs hsI
    refine ⟨(at_ s hsI).1, ?_⟩
    have a := hM _ (at_ s hsI).1.1
    rw [(at_ s hsI).2.1] at a
    show |(l s).im| ≤ |(v t).im| + 1 + M
    have h1 := abs_sub_abs_le_abs_sub (l s).im (v s).im
    have h2 := abs_sub_abs_le_abs_sub (v s).im (v t).im
    rw [abs_sub_comm] at a
    linarith
  · intro z hz hcl
    set H : Filter ℝ := comap l (𝓝 z) ⊓ 𝓝[Icc T₀ 1] t with hH
    have : H.NeBot := by
      have : (map l H).NeBot := by
        rw [hH, Filter.push_pull']
        exact hcl
      exact Filter.NeBot.of_map this
    have lz : Tendsto l H (𝓝 z) := tendsto_comap.mono_left inf_le_left
    have inX : ∀ᶠ s in H, s ∈ Icc T₀ 1 := (inf_le_right : H ≤ _) self_mem_nhdsWithin
    have lzX : Tendsto l H (𝓝[X] z) :=
      tendsto_nhdsWithin_iff.2 ⟨lz, inX.mono fun s hs => (at_ s hs).1⟩
    have a : Tendsto (fun s => Φc (l s)) H (𝓝 (Φc z)) :=
      ((hc.cont z hz.1.1).mono_left (nhdsWithin_mono _ fun w hw => hw.1)).comp lzX
    have b : Tendsto (fun s => Φc (l s)) H (𝓝 (v t)) :=
      ((vc t ht).mono_left (inf_le_right : H ≤ _)).congr' (inX.mono fun s hs => (at_ s hs).2.1.symm)
    exact inj hz.1 (at_ t ht).1 ((tendsto_nhds_unique a b).trans (at_ t ht).2.1.symm)

#print axioms IGBlueprint.Root79XCover.xcoverFin_of
#print axioms IGBlueprint.Root79XCover.tail_at
#print axioms IGBlueprint.Root79XCover.passForce_of
#print axioms IGBlueprint.Root79XCover.forceOnPiece_of

end IGBlueprint.Root79XCover
