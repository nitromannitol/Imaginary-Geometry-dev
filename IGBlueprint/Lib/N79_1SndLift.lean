import IGBlueprint.Lib.GaTransport79
import IGBlueprint.Lib.N79_1SndCrossLanding
import IGBlueprint.Lib.N79_1SndLine2Root
import IGBlueprint.Lib.N79_1SndTailRoot
import IGBlueprint.Lib.N79_1SndRayBase
import IGBlueprint.Lib.N79_1SndPinch
import IGBlueprint.Lib.N79_1SndPhiBar
import IGBlueprint.Lib.N79_1SndRayCarried

/-!
# The start of the rest of line 2 and its lift, from two parts

`Xset` is the part of the closed strip of `J` which is read between line 1 and its next translate. `tail_of` proves `TailStart`
and `TailLift` from `XSide` (two points of the inner edge of `Xset` read at one point of the new piece are equal) and `XCover`
(from the force mark on, line 2 stays in the image of `Xset`). Injectivity elsewhere and the continuity of the lift are proved
here.
-/

set_option autoImplicit false

noncomputable section
namespace IGBlueprint.Root79Tail

open IGBlueprint AnnularCut IGBlueprint.QGrow IGBlueprint.Root79Transport IGBlueprint.Root79Line2
open Set Filter Topology Complex Metric IGBlueprint.Lib.N79_1RingEdge
open scoped Real Classical

/-- The region between line `B` and its next translate. -/
def between (I : AnnularCut) (B : Curve) : Set ℂ :=
  (I.extendedLine B).above ∩ ((I.extendedLine B).translate 1).below

/-- The part of the closed strip of `J` which `Φ` reads between `B` and its translate. -/
def Xset (I J : AnnularCut) (Φ : ℂ → ℂ) (B : Curve) : Set ℂ :=
  closedStrip J.modulus ∩ closure (J.openStrip ∩ Φ ⁻¹' between I B)

/-- Two heights of the inner edge in `Xset` which are read at one point of the new piece are equal: a point of the piece is
approached from between the two lines on one side only. -/
def XSide : Prop :=
  ∀ (I J : AnnularCut) (A B : Curve) (T : ℝ) (Φ Φc : ℂ → ℂ), Grown I J A T Φ → Closes I J Φ Φc → A.Prefix B →
    ∀ G : Curve, I.ordered (B, G) → ∀ y y' : ℝ, (y : ℂ) * Complex.I ∈ Xset I J Φ B →
      (y' : ℂ) * Complex.I ∈ Xset I J Φ B → Φc (y * Complex.I) = Φc (y' * Complex.I) →
      ∀ n : ℤ, ∀ u ∈ Icc (0 : ℝ) 1, value ((A.part 0 T).run u) + n * τ = Φc (y * Complex.I) → y = y'

/-- The force mark of `J` is in `Xset`, line 2 of `I` passes through the point which it stands for, and from then on it stays
in the image of `Xset`. -/
def XCover : Prop :=
  ∀ (I J : AnnularCut) (A B G : Curve) (T : ℝ) (Φ Φc : ℂ → ℂ), Grown I J A T Φ → Closes I J Φ Φc → Second I A G →
    A.Prefix B → I.ordered (B, G) →
    (J.force : ℂ) * Complex.I ∈ Xset I J Φ B ∧
    ∃ T₀ ∈ Ico (0 : ℝ) 1, G.run T₀ = pt (Φc (J.force * Complex.I)) ∧
      ∀ t ∈ Icc T₀ 1, ∃ w ∈ Xset I J Φ B, G.run t = pt (Φc w)

section
variable {I J : AnnularCut} {A : Curve} {T : ℝ} {Φ Φc : ℂ → ℂ}

theorem closes_lim (hc : Closes I J Φ Φc) {w : ℂ} (hw : w ∈ closedStrip J.modulus) :
    Tendsto Φ (𝓝[J.openStrip] w) (𝓝 (Φc w)) := by
  have sub : J.openStrip ⊆ closedStrip J.modulus := fun z hz => ⟨hz.1.le, hz.2.le⟩
  exact ((hc.cont _ hw).mono_left (nhdsWithin_mono _ sub)).congr' (eventually_mem_nhdsWithin.mono fun z hz => hc.eq hz)

/-- The two disk lifts agree. -/
theorem lifts_eq (g : Grown I J A T Φ) : ∀ a ∈ J.openStrip, I.diskLift (Φ a) = J.diskLift a := by
  obtain ⟨hcont, hmap, hbase, -, -, -⟩ := g.reads
  have mJ : 0 < J.modulus := g.markJ.2.2.2.1
  obtain ⟨-, -, -, cI, eI, zI, -, -, -, -, -⟩ := disk_sides I g.markI
  obtain ⟨-, -, -, cJ, eJ, zJ, -, -, -, -, -⟩ := disk_sides J g.markJ
  have convJ : Convex ℝ J.openStrip := IGBlueprint.Lib.N79_2.convex_strip J.modulus
  have into : MapsTo Φ J.openStrip I.openStrip := fun z hz => (hmap z hz).1
  have same : ∀ z ∈ J.openStrip, I.diskLog (Φ z) = J.diskLog z := by
    intro z hz
    unfold AnnularCut.diskLog
    rw [g.outer, (hmap z hz).2]
  set F : ℂ → ℂ := fun z => I.diskLift (Φ z) - J.diskLift z with hF
  have Fc : ContinuousOn F J.openStrip := (cI.comp hcont into).sub cJ
  have Fe : ∀ z ∈ J.openStrip, Complex.exp (F z) = 1 := by
    intro z hz
    show Complex.exp (I.diskLift (Φ z) - J.diskLift z) = 1
    rw [Complex.exp_sub, eI _ (into hz), eJ z hz, same z hz, div_self]
    rw [← eJ z hz]
    exact Complex.exp_ne_zero _
  intro a ha
  haveI : (𝓝[J.openStrip] (J.modulus : ℂ)).NeBot := by
    have := IGBlueprint.Lib.N79_2.neBot_edge mJ 0
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at this
    exact this
  have t1 : Tendsto F (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 (0 - 0)) := by
    refine Tendsto.sub (zI.comp ?_) zJ
    exact tendsto_nhdsWithin_iff.2 ⟨hbase, eventually_mem_nhdsWithin.mono fun z hz => into hz⟩
  rw [sub_zero] at t1
  have t2 : Tendsto F (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 (F a)) :=
    tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun z hz =>
      const_log convJ.isPreconnected Fc one_ne_zero Fe ha hz)
  exact sub_eq_zero.1 (tendsto_nhds_unique t2 t1)

/-- `Φc` is injective on the outer edge. -/
theorem edge_inj (g : Grown I J A T Φ) (hc : Closes I J Φ Φc) {w w' : ℂ} (hw : w.re = J.modulus)
    (hw' : w'.re = J.modulus) (e : Φc w = Φc w') : w = w' := by
  have mJ : 0 < J.modulus := g.markJ.2.2.2.1
  have hmap := g.reads.2.1
  obtain ⟨-, -, -, -, -, -, limI, -, -, -, -⟩ := disk_sides I g.markI
  obtain ⟨-, -, -, -, -, -, limJ, -, emJ, -, -⟩ := disk_sides J g.markJ
  have key : ∀ v : ℂ, v.re = J.modulus → I.edgeAngle (Φc v).im = J.edgeAngle v.im := by
    intro v hv
    have vm : v ∈ closedStrip J.modulus := by
      show v.re ∈ Icc 0 J.modulus
      rw [hv]; exact ⟨mJ.le, le_rfl⟩
    have vre : (Φc v).re = I.modulus := (hc.edge v vm).1 hv
    have ev : (J.modulus : ℂ) + v.im * Complex.I = v := by apply Complex.ext <;> simp [hv]
    have eΦ : (I.modulus : ℂ) + (Φc v).im * Complex.I = Φc v := by apply Complex.ext <;> simp [vre]
    obtain ⟨lJ, -, imJ, hlJ⟩ := limJ v.im
    obtain ⟨lI, -, imI, hlI⟩ := limI (Φc v).im
    haveI : (𝓝[J.openStrip] ((J.modulus : ℂ) + v.im * Complex.I)).NeBot :=
      IGBlueprint.Lib.N79_2.neBot_edge mJ v.im
    rw [ev] at hlJ this
    rw [eΦ] at hlI
    have t1 : Tendsto (fun z => I.diskLift (Φ z)) (𝓝[J.openStrip] v) (𝓝 lI) :=
      hlI.comp (tendsto_nhdsWithin_iff.2
        ⟨closes_lim hc vm, eventually_mem_nhdsWithin.mono fun z hz => (hmap z hz).1⟩)
    have t2 : Tendsto (fun z => I.diskLift (Φ z)) (𝓝[J.openStrip] v) (𝓝 lJ) :=
      hlJ.congr' (eventually_mem_nhdsWithin.mono fun z hz => (lifts_eq g z hz).symm)
    have : lI = lJ := tendsto_nhds_unique t1 t2
    rw [← imI, ← imJ, this]
  have : w.im = w'.im := emJ.injective (by rw [← key w hw, ← key w' hw', e])
  exact Complex.ext (by rw [hw, hw']) this

/-- A value of `Φc` on the inner edge is not in the image of the open strip. -/
theorem base_notimg (g : Grown I J A T Φ) (hc : Closes I J Φ Φc) (y : ℝ) :
    Φc (y * Complex.I) ∉ Φ '' J.openStrip := by
  have mJ : 0 < J.modulus := g.markJ.2.2.2.1
  have sJ := strip_facts J g.markJ
  have zre : ((y : ℂ) * Complex.I).re = 0 := by simp
  have zm : (y : ℂ) * Complex.I ∈ closedStrip J.modulus :=
    show ((y : ℂ) * Complex.I).re ∈ Icc 0 J.modulus by rw [zre]; exact ⟨le_rfl, mJ.le⟩
  rintro ⟨w, hw, e⟩
  have e2 : J.logPoint w = J.logPoint (y * Complex.I) := by
    rw [← (g.reads.2.1 w hw).2, e, hc.comm _ zm]
  have hmem := sJ.mem w hw
  exact hmem.2 fun h3 => connectedComponentIn_subset _ _ h3 (e2 ▸ sJ.edge _ zre)

theorem injX (hs : XSide) (g : Grown I J A T Φ) (hc : Closes I J Φ Φc) {B G : Curve} (hB : A.Prefix B)
    (ho : I.ordered (B, G)) : InjOn Φc (Xset I J Φ B) := by
  have mI : 0 < I.modulus := g.markI.2.2.2.1
  have mJ : 0 < J.modulus := g.markJ.2.2.2.1
  have RD := read_facts I J Φ g.markI g.markJ g.outer g.reads.1 g.reads.2.1
  -- where a point goes
  have kind : ∀ w ∈ closedStrip J.modulus, (w.re = 0 ∧ (Φc w).re < I.modulus) ∨
      (w ∈ J.openStrip ∧ (Φc w).re < I.modulus) ∨ (w.re = J.modulus ∧ (Φc w).re = I.modulus) := by
    intro w hw
    rcases hw.2.lt_or_eq with h | h
    · have : (Φc w).re < I.modulus :=
        lt_of_le_of_ne (hc.maps w hw).2 fun e => h.ne ((hc.edge w hw).2 e)
      rcases hw.1.lt_or_eq with h0 | h0
      · exact Or.inr (Or.inl ⟨⟨h0, h⟩, this⟩)
      · exact Or.inl ⟨h0.symm, this⟩
    · exact Or.inr (Or.inr ⟨h, (hc.edge w hw).1 h⟩)
  have axis : ∀ w : ℂ, w.re = 0 → ((w.im : ℝ) : ℂ) * Complex.I = w := by
    intro w h
    apply Complex.ext <;> simp [h]
  intro w hw w' hw' e
  have mix : ∀ u v : ℂ, u.re = 0 → v ∈ J.openStrip → Φc u = Φc v → False := by
    intro u v hu hv h
    have := base_notimg g hc u.im
    rw [axis u hu, h, hc.eq hv] at this
    exact this ⟨v, hv, rfl⟩
  rcases kind w hw.1 with ⟨a0, a1⟩ | ⟨a0, a1⟩ | ⟨a0, a1⟩ <;>
    rcases kind w' hw'.1 with ⟨b0, b1⟩ | ⟨b0, b1⟩ | ⟨b0, b1⟩
  · have eq : Φc ((w.im : ℂ) * Complex.I) = Φc ((w'.im : ℂ) * Complex.I) := by rw [axis w a0, axis w' b0, e]
    have : w.im = w'.im := by
      by_cases hline : ∃ n : ℤ, ∃ u ∈ Icc (0 : ℝ) 1, value ((A.part 0 T).run u) + n * τ = Φc ((w.im : ℂ) * Complex.I)
      · obtain ⟨n, u, hu, h⟩ := hline
        exact hs I J A B T Φ Φc g hc hB G ho _ _ (by rw [axis w a0]; exact hw) (by rw [axis w' b0]; exact hw') eq n u hu h
      · exact (base_inj g hc).2 _ _ eq fun n u hu h => hline ⟨n, u, hu, h⟩
    rw [← axis w a0, ← axis w' b0, this]
  · exact (mix w w' a0 b0 e).elim
  · rw [e] at a1; exact absurd b1 a1.ne
  · exact (mix w' w b0 a0 e.symm).elim
  · exact RD.injOn a0 b0 (by rw [← hc.eq a0, ← hc.eq b0, e])
  · rw [e] at a1; exact absurd b1 a1.ne
  · rw [← e] at b1; exact absurd a1 b1.ne
  · rw [← e] at b1; exact absurd a1 b1.ne
  · exact edge_inj g hc a0 b0 e

end

/-- **The start of the rest and its lift**, from the two parts. -/
theorem tail_of (hs : XSide) (hx : XCover) : TailStart ∧ TailLift := by
  refine ⟨?_, ?_⟩
  · intro I J A G T Φ Φc g h2 hc
    obtain ⟨B, hB, ho⟩ := h2.ordered
    obtain ⟨-, T₀, hT₀, e, rest⟩ := hx I J A B G T Φ Φc g hc h2 hB ho
    refine ⟨T₀, hT₀, e, fun t ht => ?_⟩
    obtain ⟨w, hw, ew⟩ := rest t ht
    exact ⟨w, hw.1, ew⟩
  intro I J A G T Φ Φc g h2 hc T₀ hT₀ e0 _
  obtain ⟨B, hB, ho⟩ := h2.ordered
  obtain ⟨hF, T₁, hT₁, e1, rest⟩ := hx I J A B G T Φ Φc g hc h2 hB ho
  have : T₀ = T₁ := h2.simple ⟨hT₀.1, hT₀.2.le⟩ ⟨hT₁.1, hT₁.2.le⟩ (e0.trans e1.symm)
  subst this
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
    haveI : H.NeBot := by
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


end IGBlueprint.Root79Tail
