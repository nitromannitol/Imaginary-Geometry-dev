import IGBlueprint.Lib.N78_1SideSame
import IGBlueprint.Lib.N42_1JoinGeometry
import IGBlueprint.Lib.N29_5FinCross
import IGBlueprint.Lib.N77_4DeformPole
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N9_8D
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N29_7FinRun
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N4_5
import IGBlueprint.Lib.N4_5B

/-! Node 78.1, a piece of `means_flow`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

variable (p : PairParameters) (P : Measure DirectedPair)

/-- Near a point of the outer edge off the full path, one translate of the half disc lies in one chamber, which
reaches the edge. -/
theorem edge_chamber (I : AnnularCut) (hI : I.marked) (j : Bool) (F A : Curve) (hA : HeldCross I j F A) (y : ℝ)
    (hy : ∀ᶠ w in 𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I), I.logPoint w ∈ I.region \ F.trace) :
    ∃ n : ℤ, ∃ D ∈ I.disks A (!j), (closure D.U ∩ I.oneEdge).Nonempty ∧ ∃ g : ℂ → ℂ,
      ∀ᶠ w in 𝓝[I.openStrip] ((I.modulus : ℂ) + (y - fullTurn * n : ℝ) * Complex.I),
        g w ∈ QuantumZipper.H ∧ D.chart (pt (g w)) = pt w := by
  classical
  -- A path parametrised on the unit interval, extended by a horizontal ray at each end.
  obtain ⟨E, hE⟩ : ∃ E : (ℝ → ℂ) → ℝ → ℂ, ∀ d t, E d t =
      if t < 0 then d 0 + (t : ℂ) else if t ≤ 1 then d t else d 1 + ((t - 1 : ℝ) : ℂ) :=
    ⟨fun d t => if t < 0 then d 0 + (t : ℂ) else if t ≤ 1 then d t else d 1 + ((t - 1 : ℝ) : ℂ),
      fun _ _ => rfl⟩
  have hm : 0 < I.modulus := hI.2.2.2.1
  have pinj : Function.Injective pt := OnePoint.coe_injective
  have popen : IsOpenMap pt := OnePoint.isOpenEmbedding_coe.isOpenMap
  have pcont : Continuous pt := OnePoint.continuous_coe
  -- A curve given by a function depends only on its values on the unit interval.
  have hofFun : ∀ f g : ℝ → Sph, (∀ u ∈ Icc (0 : ℝ) 1, f u = g u) → Curve.ofFun f = Curve.ofFun g := by
    intro f g h
    unfold Curve.ofFun
    rw [show (fun p : RawCurve => ∀ u : unitInterval, p u = f u) = (fun p => ∀ u : unitInterval, p u = g u) from
      funext fun p => propext (forall_congr' fun u => by rw [h u u.2])]
  -- Components in the plane and on the sphere.
  have hptcc : ∀ (S : Set ℂ) (z : ℂ), z ∈ S →
      pt '' connectedComponentIn S z = connectedComponentIn (pt '' S) (pt z) := by
    intro S z hz
    apply Subset.antisymm
    · exact (isPreconnected_connectedComponentIn.image _ pcont.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem _ (mem_connectedComponentIn hz)) (image_mono (connectedComponentIn_subset _ _))
    · have hCr : connectedComponentIn (pt '' S) (pt z) ⊆ range pt :=
        (connectedComponentIn_subset _ _).trans (image_subset_range _ _)
      have hpre : IsPreconnected (pt ⁻¹' connectedComponentIn (pt '' S) (pt z)) :=
        isPreconnected_connectedComponentIn.preimage_of_isOpenMap pinj popen hCr
      have hsub : pt ⁻¹' connectedComponentIn (pt '' S) (pt z) ⊆ connectedComponentIn S z :=
        hpre.subset_connectedComponentIn (show pt z ∈ _ from mem_connectedComponentIn (mem_image_of_mem _ hz))
          fun w hw => pinj.mem_set_image.1 (connectedComponentIn_subset _ _ hw)
      intro q hq
      obtain ⟨w, rfl⟩ := hCr hq
      exact ⟨w, hsub hq, rfl⟩
  -- A connected set off a proper line lies on one side.
  have hside : ∀ f : ℝ → ℂ, IGBlueprint.Lib.N29_1.ProperLine f → ∀ S : Set ℂ, IsPreconnected S →
      Disjoint S (range f) → ∀ w ∈ S,
        (w ∈ IGBlueprint.Lib.N29_1.upSet f → S ⊆ IGBlueprint.Lib.N29_1.upSet f) ∧
        (w ∈ IGBlueprint.Lib.N29_1.downSet f → S ⊆ IGBlueprint.Lib.N29_1.downSet f) := by
    intro f hf S hS hd w hw
    obtain ⟨hU, hD, hUD, hcov, -⟩ := hf.sides
    have hsub : S ⊆ IGBlueprint.Lib.N29_1.upSet f ∪ IGBlueprint.Lib.N29_1.downSet f := by
      rw [hcov]; exact fun x hx hr => Set.disjoint_left.1 hd hx hr
    exact ⟨fun h => hS.subset_left_of_subset_union hU hD hUD hsub ⟨w, hw, h⟩,
      fun h => hS.subset_right_of_subset_union hU hD hUD hsub ⟨w, hw, h⟩⟩
  -- A path across the closed strip, extended by its two rays, is a proper line.
  have hproper : ∀ d : ℝ → ℂ, ContinuousOn d (Icc 0 1) → InjOn d (Icc 0 1) →
      (∀ t ∈ Icc (0 : ℝ) 1, (d t).re ∈ Icc 0 I.modulus) → (d 0).re = 0 → (d 1).re = I.modulus →
      IGBlueprint.Lib.N29_1.ProperLine (E d) := by
    intro d hdc hdi hdr h0 h1
    have e1 : ∀ u, u < 0 → E d u = d 0 + (u : ℂ) := fun u h => by rw [hE, if_pos h]
    have e2 : ∀ u ∈ Icc (0 : ℝ) 1, E d u = d u := fun u h => by rw [hE, if_neg (not_lt.2 h.1), if_pos h.2]
    have e3 : ∀ u, 1 < u → E d u = d 1 + ((u - 1 : ℝ) : ℂ) := fun u h => by
      rw [hE, if_neg (by linarith), if_neg (not_le.2 h)]
    have r1 : ∀ u, u < 0 → (E d u).re = u := fun u h => by
      rw [e1 u h, Complex.add_re, Complex.ofReal_re, h0, zero_add]
    have r3 : ∀ u, 1 < u → (E d u).re = I.modulus + (u - 1) := fun u h => by
      rw [e3 u h, Complex.add_re, Complex.ofReal_re, h1]
    have r2 : ∀ u ∈ Icc (0 : ℝ) 1, (E d u).re ∈ Icc 0 I.modulus := fun u h => by
      rw [e2 u h]; exact hdr u h
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hEp : E d = fun t => d (projIcc (0 : ℝ) 1 zero_le_one t) +
          ((t - projIcc (0 : ℝ) 1 zero_le_one t : ℝ) : ℂ) := by
        funext t
        rcases lt_or_ge t 0 with h | h
        · rw [e1 t h, projIcc_of_le_left zero_le_one h.le] <;> simp
        rcases le_or_gt t 1 with h' | h'
        · rw [e2 t ⟨h, h'⟩, projIcc_of_mem zero_le_one ⟨h, h'⟩] <;> simp
        · rw [e3 t h', projIcc_of_right_le zero_le_one h'.le] <;> simp
      rw [hEp]
      exact (hdc.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        fun t => (projIcc (0 : ℝ) 1 zero_le_one t).2).add
        (Complex.continuous_ofReal.comp (continuous_id.sub (continuous_subtype_val.comp continuous_projIcc)))
    · intro s t hst
      have key : ∀ u v, u < 0 → E d u = E d v → u = v := by
        intro u v hu h
        have hr' := congrArg Complex.re h
        rw [r1 u hu] at hr'
        rcases lt_or_ge v 0 with hv | hv
        · rw [r1 v hv] at hr'; exact hr'
        rcases le_or_gt v 1 with hv' | hv'
        · exfalso; linarith [(r2 v ⟨hv, hv'⟩).1]
        · rw [r3 v hv'] at hr'; exfalso; linarith
      have key2 : ∀ u v, 1 < u → E d u = E d v → u = v := by
        intro u v hu h
        have hr' := congrArg Complex.re h
        rw [r3 u hu] at hr'
        rcases lt_or_ge v 0 with hv | hv
        · rw [r1 v hv] at hr'; exfalso; linarith
        rcases le_or_gt v 1 with hv' | hv'
        · exfalso; linarith [(r2 v ⟨hv, hv'⟩).2]
        · rw [r3 v hv'] at hr'; linarith
      rcases lt_or_ge s 0 with hs | hs
      · exact key s t hs hst
      rcases lt_or_ge t 0 with ht | ht
      · exact (key t s ht hst.symm).symm
      rcases lt_or_ge 1 s with hs' | hs'
      · exact key2 s t hs' hst
      rcases lt_or_ge 1 t with ht' | ht'
      · exact (key2 t s ht' hst.symm).symm
      · rw [e2 s ⟨hs, hs'⟩, e2 t ⟨ht, ht'⟩] at hst
        exact hdi ⟨hs, hs'⟩ ⟨ht, ht'⟩ hst
    · refine tendsto_atBot_atBot.2 fun B => ⟨min (-1) B, fun u hu => ?_⟩
      have hu0 : u < 0 := by linarith [min_le_left (-1) B]
      show (E d u).re ≤ B
      rw [r1 u hu0]; linarith [min_le_right (-1) B]
    · refine tendsto_atTop_atTop.2 fun B => ⟨max 2 (B + 1), fun u hu => ?_⟩
      have hu1 : 1 < u := by linarith [le_max_left 2 (B + 1)]
      show B ≤ (E d u).re
      rw [r3 u hu1]; linarith [le_max_right 2 (B + 1)]
  -- Deck translations commute with the extension.
  have hdeck : ∀ (d : ℝ → ℂ) (n : ℤ), deck n ∘ E d = E (deck n ∘ d) := by
    intro d n; funext t
    simp only [Function.comp_apply, hE]
    split_ifs <;> simp only [deck] <;> ring
  -- A point left of the strip lies on the side of the line given by its height.
  have hleft : ∀ d : ℝ → ℂ, IGBlueprint.Lib.N29_1.ProperLine (E d) →
      (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (d t).re) → (d 0).re = 0 → ∀ z : ℂ, z.re ≤ 0 →
      (z.im ≤ (d 0).im → z ∈ closure (IGBlueprint.Lib.N29_1.downSet (E d))) ∧
      ((d 0).im ≤ z.im → z ∈ closure (IGBlueprint.Lib.N29_1.upSet (E d))) := by
    intro d hf hd0 h0 z hz
    have e1 : ∀ u, u < 0 → E d u = d 0 + (u : ℂ) := fun u h => by rw [hE, if_pos h]
    have hre : ∀ u, 0 ≤ u → 0 ≤ (E d u).re := by
      intro u hu
      rw [hE, if_neg (not_lt.2 hu)]
      split_ifs with h1
      · exact hd0 u ⟨hu, h1⟩
      · rw [Complex.add_re, Complex.ofReal_re]
        have := hd0 1 ⟨zero_le_one, le_rfl⟩
        linarith [(not_le.1 h1)]
    have hon : ∀ w : ℂ, w.re < 0 → w ∈ range (E d) → w.im = (d 0).im := by
      rintro w hw ⟨u, rfl⟩
      rcases lt_or_ge u 0 with hu | hu
      · rw [e1 u hu, Complex.add_im, Complex.ofReal_im, add_zero]
      · exact absurd (hre u hu) (not_le.2 hw)
    have hz0 : z.im = (d 0).im → z ∈ range (E d) := by
      intro him
      rcases hz.lt_or_eq with h | h
      · refine ⟨z.re, ?_⟩
        rw [e1 _ h]; apply Complex.ext <;> simp [him, h0]
      · refine ⟨0, ?_⟩
        rw [hE, if_neg (lt_irrefl 0), if_pos zero_le_one]; apply Complex.ext <;> simp [him, h0, h]
    have hcl := hf.subset_closure_sides
    have hSc : IsPreconnected ((fun s : ℝ => z - (s : ℂ)) '' Icc 0 1) :=
      isPreconnected_Icc.image _ (by fun_prop)
    have hz1 : z - 1 ∈ (fun s : ℝ => z - (s : ℂ)) '' Icc 0 1 := ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
    have hzS : z ∈ (fun s : ℝ => z - (s : ℂ)) '' Icc 0 1 := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
    have hSd : z ∉ range (E d) → z.im ≠ (d 0).im →
        Disjoint ((fun s : ℝ => z - (s : ℂ)) '' Icc 0 1) (range (E d)) := by
      intro hn hne
      rw [Set.disjoint_left]
      rintro w ⟨s, hs, rfl⟩ hw
      rcases hs.1.lt_or_eq with h | h
      · have := hon _ (by simp; linarith) hw
        simp at this; exact hne this
      · rw [← h] at hw; simp at hw; exact hn hw
    constructor
    · intro him
      by_cases hn : z ∈ range (E d)
      · exact (hcl hn).2
      have hne : z.im ≠ (d 0).im := fun h => hn (hz0 h)
      have hlt : z.im < (d 0).im := lt_of_le_of_ne him hne
      apply subset_closure
      refine ((hside _ hf _ hSc (hSd hn hne) _ hz1).2 ?_) hzS
      refine hf.mem_downSet_of_ray fun t ht hr => ?_
      have := hon _ (by simp; linarith) hr
      simp at this; linarith
    · intro him
      by_cases hn : z ∈ range (E d)
      · exact (hcl hn).1
      have hne : z.im ≠ (d 0).im := fun h => hn (hz0 h)
      have hlt : (d 0).im < z.im := lt_of_le_of_ne him (Ne.symm hne)
      apply subset_closure
      refine ((hside _ hf _ hSc (hSd hn hne) _ hz1).1 ?_) hzS
      refine hf.mem_upSet_of_ray fun t ht hr => ?_
      have := hon _ (by simp; linarith) hr
      simp at this; linarith
  -- The values of a held path in the plane.
  have hheld : ∀ Y : Curve, Y.Simple → Y.finish ∈ I.oneEdge → Y.trace ⊆ closure I.strip →
      Y.firstTime I.oneEdge = 1 → pole ∉ Y.trace →
      Continuous (fun t => value (Y.run t)) ∧ InjOn (fun t => value (Y.run t)) (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (value (Y.run t)).re ∈ Icc 0 I.modulus) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, (value (Y.run t)).re < I.modulus) ∧ (value (Y.run 1)).re = I.modulus ∧
      ∀ t, Y.run t = pt (value (Y.run t)) := by
    intro Y hs hf htr hft hp
    have hpv : ∀ t, Y.run t = pt (value (Y.run t)) := by
      intro t
      have hnp : Y.run t ≠ pole := fun h => hp (h ▸ IGBlueprint.Lib.N9_8.run_mem_trace Y t)
      cases h : Y.run t with
      | none => exact absurd h hnp
      | some z => rfl
    have hcl : ∀ z : ℂ, pt z ∈ closure I.strip → z.re ∈ Icc 0 I.modulus := by
      intro z hz
      have h2 : z ∈ pt ⁻¹' closure I.strip := hz
      rw [popen.preimage_closure_eq_closure_preimage pcont] at h2
      unfold AnnularCut.strip at h2
      rw [preimage_image_eq _ pinj] at h2
      have hc : IsClosed (Complex.re ⁻¹' Icc 0 I.modulus) := isClosed_Icc.preimage Complex.continuous_re
      have h3 : z ∈ Complex.re ⁻¹' Icc 0 I.modulus := closure_minimal (t := Complex.re ⁻¹' Icc 0 I.modulus)
        (fun w hw => Ioo_subset_Icc_self (show w.re ∈ Ioo 0 I.modulus from hw)) hc h2
      exact h3
    have hgc : Continuous (fun t => value (Y.run t)) := by
      refine (OnePoint.isOpenEmbedding_coe (X := ℂ)).isEmbedding.continuous_iff.2 ?_
      have : ((↑) : ℂ → Sph) ∘ (fun t => value (Y.run t)) = Y.run := funext fun t => (hpv t).symm
      rw [this]; exact IGBlueprint.Lib.N17_2Window.continuous_run Y
    have hr : ∀ t ∈ Icc (0 : ℝ) 1, (value (Y.run t)).re ∈ Icc 0 I.modulus := by
      intro t ht
      apply hcl
      rw [← hpv t]
      exact htr ⟨t, ht, rfl⟩
    refine ⟨hgc, fun s hs' t ht hst => hs hs' ht
      ((hpv s).trans ((congrArg pt hst).trans (hpv t).symm)), hr, ?_, ?_, hpv⟩
    · intro t ht
      refine lt_of_le_of_ne (hr t ⟨ht.1, ht.2.le⟩).2 fun heq => ?_
      have hmem : Y.run t ∈ I.oneEdge := by rw [hpv t]; exact ⟨_, heq, rfl⟩
      have : Y.firstTime I.oneEdge ≤ t := by
        unfold Curve.firstTime
        exact csInf_le ⟨0, by rintro s (rfl | ⟨hs, -⟩); exacts [zero_le_one, hs.1]⟩
          (Or.inr ⟨⟨ht.1, ht.2.le⟩, hmem⟩)
      rw [hft] at this; linarith [ht.2]
    · obtain ⟨z, hz, hzeq⟩ := hf
      rw [show Y.run 1 = pt z from hzeq.symm]; exact hz
  have hext : ∀ Y : Curve, (I.extendedLine Y).pos = E (fun t => value (Y.run t)) := by
    intro Y; funext t; rw [hE]; rfl
  -- The force lies strictly between the driver and its translate.
  have hsepP : ∀ Q : DirectedPair, I.ordered Q → I.force - I.driver ∈ Ioo 0 fullTurn := by
    intro Q o
    have hIcc : I.force - I.driver ∈ Icc 0 fullTurn := hI.2.2.2.2.2.2.1
    have q1 : Q.1.start = I.start false := (o.1 false).2.1
    have q2 : Q.2.start = I.start true := (o.1 true).2.1
    have s1 : value Q.1.start = (I.driver : ℂ) * Complex.I := by rw [q1]; rfl
    have s2 : value Q.2.start = (I.force : ℂ) * Complex.I := by rw [q2]; rfl
    have hpos : ∀ (Y : Curve) (k : ℤ) (r : ℝ), r < 0 →
        ((I.extendedLine Y).translate k).pos r = deck k (value Y.start + r) := by
      intro Y k r hr; show deck k (if r < 0 then _ else _) = _; rw [if_pos hr]
    have hpiece : ∀ (a b : Passage), (∀ r : ℝ, r < 0 → a.pos r = b.pos r) →
        a.piece (-2) (-1) = b.piece (-2) (-1) := by
      intro a b h
      apply hofFun
      intro x hx
      show pt (a.pos _) = pt (b.pos _)
      rw [h _ (by linarith [hx.2])]
    refine ⟨lt_of_le_of_ne hIcc.1 fun h0 => ?_, lt_of_le_of_ne hIcc.2 fun h1 => ?_⟩
    · refine (o.2.2 0).2.2.1 ⟨-2, trivial, -1, trivial, -2, trivial, -1, trivial, by norm_num, by norm_num,
        hpiece _ _ fun r hr => ?_⟩
      rw [hpos _ _ _ hr, hpos _ _ _ hr, s1, s2]
      have : I.force = I.driver := by linarith
      rw [this]
    · refine (o.2.2 0).2.2.2 ⟨-2, trivial, -1, trivial, -2, trivial, -1, trivial, by norm_num, by norm_num,
        hpiece _ _ fun r hr => ?_⟩
      rw [hpos _ _ _ hr, hpos _ _ _ hr, s1, s2]
      have : I.force = I.driver + fullTurn := by linarith
      simp only [deck]; push_cast; rw [this]; push_cast; ring
  -- Each of the two held paths is a simple path across the closed strip avoiding the pole.
  have hcomp : ∀ Q : DirectedPair, I.ordered Q → ∀ (s : Bool) (Y : Curve), Y = (if s then Q.2 else Q.1) →
      Y.Simple ∧ Y.start = I.start s ∧ Y.finish ∈ I.oneEdge ∧ Y.trace ⊆ closure I.strip ∧
        Y.firstTime I.oneEdge = 1 ∧ pole ∉ Y.trace := by
    intro Q o s Y hY
    have hnp := IGBlueprint.Lib.N77_4.no_pole ⟨I.modulus, I.driver, I.force⟩ _ _
      ⟨(o.1 false).1, (o.1 false).2.1, (o.1 false).2.2.1, (o.1 false).2.2.2.1⟩
      ⟨(o.1 true).1, (o.1 true).2.1, (o.1 true).2.2.1, (o.1 true).2.2.2.1⟩
      (fun j => ⟨(o.2.2 j).1, (o.2.2 j).2.1⟩)
    subst hY
    cases s
    · exact ⟨(o.1 false).1, (o.1 false).2.1, (o.1 false).2.2.1, (o.1 false).2.2.2.1,
        (o.1 false).2.2.2.2.1, hnp.1⟩
    · exact ⟨(o.1 true).1, (o.1 true).2.1, (o.1 true).2.2.1, (o.1 true).2.2.2.1,
        (o.1 true).2.2.2.2.1, hnp.2⟩
  obtain ⟨X, hX⟩ := hA.1
  have hsep := hsepP _ hX
  have hAf := hcomp _ hX j A (by cases j <;> rfl)
  obtain ⟨gc, gi, gre, glt, g1, gpv⟩ := hheld A hAf.1 hAf.2.2.1 hAf.2.2.2.1 hAf.2.2.2.2.1 hAf.2.2.2.2.2
  -- The closed strip, and the continuity of the logarithmic chart on it.
  have hcls : closure I.openStrip = Complex.re ⁻¹' Icc 0 I.modulus := by
    show closure (Complex.re ⁻¹' Ioo 0 I.modulus) = _
    rw [Complex.closure_preimage_re, closure_Ioo hm.ne]
  have hlogc : ContinuousOn I.logPoint (Complex.re ⁻¹' Icc 0 I.modulus) := by
    have hcm : ContinuousOn I.map (closure (pt '' AnnularCut.ring I.modulus)) := hI.2.2.2.2.1.2
    show ContinuousOn (fun z => I.map (pt (Complex.exp (z - I.modulus)))) _
    have hfc : Continuous (fun z : ℂ => pt (Complex.exp (z - I.modulus))) :=
      pcont.comp (Complex.continuous_exp.comp (continuous_id.sub continuous_const))
    refine hcm.comp (f := fun z => pt (Complex.exp (z - I.modulus))) hfc.continuousOn ?_
    rw [← hcls]
    refine fun w hw => closure_mono ?_
      (image_closure_subset_closure_image (f := fun z => pt (Complex.exp (z - I.modulus))) hfc
        (mem_image_of_mem _ hw))
    rintro _ ⟨v, hv, rfl⟩
    have hv' : v.re ∈ Ioo 0 I.modulus := hv
    refine ⟨_, ?_, rfl⟩
    show Real.exp (-I.modulus) < ‖_‖ ∧ ‖_‖ < 1
    rw [Complex.norm_exp]
    simp only [Complex.sub_re, Complex.ofReal_re]
    refine ⟨Real.exp_lt_exp.2 (by linarith [hv'.1]), ?_⟩
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith [hv'.2])
  -- The chart is periodic under the deck translations.
  have hper : ∀ (n : ℤ) (w : ℂ), I.logPoint (deck n w) = I.logPoint w := by
    intro n w
    have : Complex.exp (deck n w - I.modulus) = Complex.exp (w - I.modulus) := by
      rw [show deck n w - (I.modulus : ℂ) = (w - I.modulus) + n * (2 * π * Complex.I) by
        unfold deck fullTurn; push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    unfold AnnularCut.logPoint; rw [this]
  -- The held path is mapped into the full path.
  have hinF : ∀ t ∈ Icc (0 : ℝ) 1, I.logPoint (value (A.run t)) ∈ F.trace := by
    intro t ht
    have hFc := IGBlueprint.Lib.N17_2Window.continuous_run F
    have e : (A.map (I.logPoint ∘ value)).trace ⊆ F.trace := by
      rw [hA.2.1]
      unfold Curve.part
      rw [IGBlueprint.Lib.N30_2Trace.trace_ofFun]
      · rintro _ ⟨s, -, rfl⟩; exact IGBlueprint.Lib.N9_8.run_mem_trace F _
      · exact Continuous.continuousOn (by fun_prop)
    apply e
    show I.logPoint (value (A.run t)) ∈ (Curve.ofFun ((I.logPoint ∘ value) ∘ A.run)).trace
    rw [IGBlueprint.Lib.N30_2Trace.trace_ofFun]
    · exact ⟨t, ht, rfl⟩
    · exact hlogc.comp gc.continuousOn fun u hu => gre u hu
  -- The end of the held path is not a lift of the point of the outer edge.
  have hy0 : ∀ n : ℤ, y - fullTurn * n ≠ (value A.finish).im := by
    intro n hn
    have hend : deck n (value (A.run 1)) = (I.modulus : ℂ) + y * Complex.I := by
      apply Complex.ext
      · simp [deck, g1]
      · have : (value (A.run 1)).im = (value A.finish).im := rfl
        simp [deck, this]; linarith
    have hre1 : Tendsto (fun t => (value (A.run t)).re) (𝓝[<] 1) (𝓝 I.modulus) := by
      have := (Complex.continuous_re.comp gc).tendsto 1
      rw [Function.comp_apply, g1] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hlim : Tendsto (fun t => deck n (value (A.run t))) (𝓝[<] 1)
        (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · rw [← hend]
        exact ((show Continuous fun t => deck n (value (A.run t)) by unfold deck; fun_prop).tendsto 1).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one, hre1.eventually (lt_mem_nhds hm)] with t ht hpos
        show (deck n (value (A.run t))).re ∈ Ioo 0 I.modulus
        have : (deck n (value (A.run t))).re = (value (A.run t)).re := by simp [deck]
        rw [this]
        exact ⟨hpos, glt t ⟨ht.1.le, ht.2⟩⟩
    obtain ⟨t, ht, hFt⟩ := ((show ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo 0 1 from Ioo_mem_nhdsLT zero_lt_one).and
      (hlim.eventually hy)).exists
    rw [hper] at hFt
    exact hFt.2 (hinF t ⟨ht.1.le, ht.2.le⟩)
  -- A segment of the imaginary axis followed by the end of a path which starts on the axis.
  have bent : ∀ (d : ℝ → ℂ) (t h0 h : ℝ), Continuous d → InjOn d (Icc 0 1) →
      (∀ s ∈ Icc (0 : ℝ) 1, (d s).re ∈ Icc 0 I.modulus) → (∀ s ∈ Ico (0 : ℝ) 1, (d s).re < I.modulus) →
      t ∈ Ico (0 : ℝ) 1 → d t = (h : ℂ) * Complex.I → h ≠ h0 →
      (∀ s ∈ Ioc t 1, ∀ y ∈ uIcc h0 h, d s ≠ (y : ℂ) * Complex.I) →
      ∃ b : ℝ → ℂ, ContinuousOn b (Icc 0 1) ∧ InjOn b (Icc 0 1) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, (b s).re ∈ Icc 0 I.modulus) ∧ (∀ s ∈ Ico (0 : ℝ) 1, (b s).re < I.modulus) ∧
        b 0 = (h0 : ℂ) * Complex.I ∧ b 1 = d 1 ∧
        b '' Icc 0 1 = (fun y : ℝ => (y : ℂ) * Complex.I) '' uIcc h0 h ∪
          (fun s => d (t + (1 - t) * s)) '' Icc 0 1 := by
    intro d t h0 h hdc hdi hdr hdlt ht hdt hne hav
    obtain ⟨b, hb⟩ : ∃ b : ℝ → ℂ, ∀ s, b s = if s ≤ 1 / 2 then ((h0 + 2 * s * (h - h0) : ℝ) : ℂ) * Complex.I
        else d (t + (1 - t) * (2 * s - 1)) := ⟨_, fun _ => rfl⟩
    have ht1 : 0 < 1 - t := sub_pos.2 ht.2
    have hseg : ∀ s ∈ Icc (0 : ℝ) (1 / 2), h0 + 2 * s * (h - h0) ∈ uIcc h0 h := fun s hs => by
      rw [← segment_eq_uIcc]
      exact ⟨1 - 2 * s, 2 * s, by linarith [hs.2], by linarith [hs.1], by ring,
        by simp only [smul_eq_mul]; ring⟩
    have hpar : ∀ s : ℝ, 1 / 2 < s → s ≤ 1 → t + (1 - t) * (2 * s - 1) ∈ Ioc t 1 := fun s h1 h2 =>
      ⟨by nlinarith, by nlinarith⟩
    have hpar' : ∀ s : ℝ, 1 / 2 < s → s ≤ 1 → t + (1 - t) * (2 * s - 1) ∈ Icc (0 : ℝ) 1 := fun s h1 h2 =>
      ⟨ht.1.trans (hpar s h1 h2).1.le, (hpar s h1 h2).2⟩
    have hb1 : b 1 = d 1 := by
      rw [hb, if_neg (by norm_num)]; congr 1; ring
    refine ⟨b, ?_, ?_, ?_, ?_, ?_, hb1, ?_⟩
    · rw [funext hb]
      refine (Continuous.if_le (by fun_prop) (hdc.comp (by fun_prop)) continuous_id continuous_const
        fun s (hs : s = 1 / 2) => ?_).continuousOn
      subst hs
      show (((h0 + 2 * (1 / 2) * (h - h0) : ℝ)) : ℂ) * Complex.I = d (t + (1 - t) * (2 * (1 / 2) - 1))
      rw [show h0 + 2 * (1 / 2) * (h - h0) = h by ring,
        show t + (1 - t) * (2 * (1 / 2) - 1) = t by ring, hdt]
    · have mix : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, x ≤ 1 / 2 → ¬ y ≤ 1 / 2 → b x ≠ b y := by
        intro x hx y hy h1 h2 e
        rw [hb x, hb y, if_pos h1, if_neg h2] at e
        exact hav _ (hpar y (not_le.1 h2) hy.2) _ (hseg x ⟨hx.1, h1⟩) e.symm
      intro x hx y hy e
      by_cases h1 : x ≤ 1 / 2 <;> by_cases h2 : y ≤ 1 / 2
      · rw [hb x, hb y, if_pos h1, if_pos h2] at e
        have e1 := congrArg Complex.im e
        rw [Complex.mul_I_im, Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_re] at e1
        have e2 := mul_right_cancel₀ (sub_ne_zero.2 hne) (show 2 * x * (h - h0) = 2 * y * (h - h0) by linarith)
        linarith
      · exact absurd e (mix x hx y hy h1 h2)
      · exact absurd e.symm (mix y hy x hx h2 h1)
      · rw [hb x, hb y, if_neg h1, if_neg h2] at e
        have e1 := hdi (hpar' x (not_le.1 h1) hx.2) (hpar' y (not_le.1 h2) hy.2) e
        have e2 := mul_left_cancel₀ ht1.ne' (show (1 - t) * (2 * x - 1) = (1 - t) * (2 * y - 1) by linarith)
        linarith
    · intro s hs
      rw [hb]; split_ifs with h1
      · rw [Complex.mul_I_re, Complex.ofReal_im, neg_zero]; exact ⟨le_rfl, hm.le⟩
      · exact hdr _ (hpar' s (not_le.1 h1) hs.2)
    · intro s hs
      rw [hb]; split_ifs with h1
      · rw [Complex.mul_I_re, Complex.ofReal_im, neg_zero]; exact hm
      · exact hdlt _ ⟨(hpar' s (not_le.1 h1) hs.2.le).1, by nlinarith [hs.2]⟩
    · rw [hb, if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
    · apply Subset.antisymm
      · rintro _ ⟨s, hs, rfl⟩
        rw [hb]; split_ifs with h1
        · exact Or.inl ⟨_, hseg s ⟨hs.1, h1⟩, rfl⟩
        · exact Or.inr ⟨2 * s - 1, ⟨by linarith [not_le.1 h1], by linarith [hs.2]⟩, rfl⟩
      · rintro z (⟨y, hy, rfl⟩ | ⟨s, hs, rfl⟩)
        · rw [← segment_eq_uIcc] at hy
          obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hy
          refine ⟨q / 2, ⟨by linarith, by linarith⟩, ?_⟩
          rw [hb, if_pos (by linarith : q / 2 ≤ 1 / 2)]
          exact congrArg (fun r : ℝ => (r : ℂ) * Complex.I)
            (by simp only [smul_eq_mul]; rw [show p = 1 - q by linarith]; ring)
        · rcases hs.1.lt_or_eq with h1 | h1
          · refine ⟨(s + 1) / 2, ⟨by linarith, by linarith [hs.2]⟩, ?_⟩
            rw [hb, if_neg (by linarith : ¬(s + 1) / 2 ≤ 1 / 2)]; congr 1; ring
          · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
            rw [hb, if_pos le_rfl, ← h1]
            show _ = d (t + (1 - t) * 0)
            rw [mul_zero, add_zero, hdt]
            exact congrArg (fun r : ℝ => (r : ℂ) * Complex.I) (by ring)
  -- The line of a bent path lies in a set which holds the left half-strip of the segment and the old path.
  have hrange : ∀ (S : Set ℂ) (b d : ℝ → ℂ) (t h0 h : ℝ), b 0 = (h0 : ℂ) * Complex.I → b 1 = d 1 →
      b '' Icc 0 1 = (fun y : ℝ => (y : ℂ) * Complex.I) '' uIcc h0 h ∪
        (fun s => d (t + (1 - t) * s)) '' Icc 0 1 → t ∈ Ico (0 : ℝ) 1 →
      (∀ y ∈ uIcc h0 h, ∀ z : ℂ, z.re ≤ 0 → z.im = y → z ∈ S) → (∀ s ∈ Icc (0 : ℝ) 1, d s ∈ S) →
      (∀ r : ℝ, 0 ≤ r → d 1 + (r : ℂ) ∈ S) → range (E b) ⊆ S := by
    intro S b d t h0 h h0e h1e him ht hax hd hr
    rintro _ ⟨u, rfl⟩
    rw [hE]
    split_ifs with hu hu'
    · refine hax h0 left_mem_uIcc _ ?_ ?_ <;> simp [h0e, hu.le]
    · have : b u ∈ b '' Icc 0 1 := ⟨u, ⟨not_lt.1 hu, hu'⟩, rfl⟩
      rw [him] at this
      rcases this with ⟨y, hy, e⟩ | ⟨s, hs, e⟩
      · rw [← e]; exact hax y hy _ (by simp) (by simp)
      · rw [← e]; exact hd _ ⟨by nlinarith [ht.1, ht.2, hs.1], by nlinarith [ht.2, hs.2]⟩
    · rw [h1e]; exact hr _ (by linarith [not_le.1 hu'])
  have hinE : ∀ d : ℝ → ℂ, (∀ s ∈ Icc (0 : ℝ) 1, d s ∈ range (E d)) ∧
      (∀ r : ℝ, 0 ≤ r → d 1 + (r : ℂ) ∈ range (E d)) := by
    intro d
    refine ⟨fun s hs => ⟨s, by rw [hE, if_neg (not_lt.2 hs.1), if_pos hs.2]⟩, fun r hr => ⟨1 + r, ?_⟩⟩
    rw [hE, if_neg (by linarith)]
    split_ifs with h
    · obtain rfl : r = 0 := by linarith
      simp
    · simp
  -- A path across the closed strip.
  let Pth : (ℝ → ℂ) → Prop := fun d => Continuous d ∧ InjOn d (Icc 0 1) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, (d s).re ∈ Icc 0 I.modulus) ∧ (∀ s ∈ Ico (0 : ℝ) 1, (d s).re < I.modulus) ∧
    (d 0).re = 0 ∧ (d 1).re = I.modulus
  -- The two bent paths of the pieces, from the three ordered lines: below, moving, above.
  have bentk : ∀ (p1 m p2 : ℝ → ℂ) (t1 t2 h1 h2 : ℝ), Pth p1 → Pth m → Pth p2 →
      IGBlueprint.Lib.N29_5Fin.Below (E p1) (E m) → IGBlueprint.Lib.N29_5Fin.Below (E m) (E p2) →
      t1 ∈ Ico (0 : ℝ) 1 → t2 ∈ Ico (0 : ℝ) 1 → p1 t1 = (h1 : ℂ) * Complex.I → p2 t2 = (h2 : ℂ) * Complex.I →
      (p1 0).im ≤ h1 → h1 < (m 0).im → (m 0).im < h2 → h2 ≤ (p2 0).im →
      (∀ s ∈ Ioc t1 1, ∀ y ∈ Icc h1 (m 0).im, p1 s ≠ (y : ℂ) * Complex.I) →
      (∀ s ∈ Ioc t2 1, ∀ y ∈ Icc (m 0).im h2, p2 s ≠ (y : ℂ) * Complex.I) →
      ∃ b c : ℝ → ℂ,
        ContinuousOn b (Icc 0 1) ∧ InjOn b (Icc 0 1) ∧ ContinuousOn c (Icc 0 1) ∧ InjOn c (Icc 0 1) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, (b t).re ∈ Icc 0 I.modulus) ∧ (∀ t ∈ Icc (0 : ℝ) 1, (c t).re ∈ Icc 0 I.modulus) ∧
        (∀ t ∈ Ico (0 : ℝ) 1, (b t).re < I.modulus) ∧ (∀ t ∈ Ico (0 : ℝ) 1, (c t).re < I.modulus) ∧
        (b 0).re = 0 ∧ b 0 = c 0 ∧ (b 1).re = I.modulus ∧ c 1 = p2 1 ∧ b 1 = p1 1 ∧
        b '' Icc 0 1 = (fun y : ℝ => (y : ℂ) * Complex.I) '' uIcc (m 0).im h1 ∪
          (fun s => p1 (t1 + (1 - t1) * s)) '' Icc 0 1 ∧
        c '' Icc 0 1 = (fun y : ℝ => (y : ℂ) * Complex.I) '' uIcc (m 0).im h2 ∪
          (fun s => p2 (t2 + (1 - t2) * s)) '' Icc 0 1 ∧
        IGBlueprint.Lib.N29_1.upSet (E b) ∩ IGBlueprint.Lib.N29_1.downSet (E c) ⊆
          IGBlueprint.Lib.N29_1.upSet (E p1) ∩ IGBlueprint.Lib.N29_1.downSet (E p2) ∧
        IGBlueprint.Lib.N29_5Fin.Below (E b) (E c) := by
    intro p1 m p2 t1 t2 h1 h2 P1 M P2 l1 l2 ht1 ht2 e1 e2 i1 i2 i3 i4 av1 av2
    obtain ⟨k1, n1, r1, s1, z1, o1⟩ := P1
    obtain ⟨km, nm, rm, -, zm, om⟩ := M
    obtain ⟨k2, n2, r2, s2, z2, o2⟩ := P2
    obtain ⟨h0, hh0⟩ : ∃ h0, h0 = (m 0).im := ⟨_, rfl⟩
    rw [← hh0] at i2 i3 av1 av2 ⊢
    have u1 : uIcc h0 h1 = Icc h1 h0 := uIcc_of_ge i2.le
    have u2 : uIcc h0 h2 = Icc h0 h2 := uIcc_of_le i3.le
    obtain ⟨b, bc, bi, br, blt, b0, b1, bim⟩ := bent p1 t1 h0 h1 k1 n1 r1 s1 ht1 e1 i2.ne (by rw [u1]; exact av1)
    obtain ⟨c, cc, ci, cr, clt, c0, c1, cim⟩ := bent p2 t2 h0 h2 k2 n2 r2 s2 ht2 e2 i3.ne' (by rw [u2]; exact av2)
    have E1 := hproper p1 k1.continuousOn n1 r1 z1 o1
    have Em := hproper m km.continuousOn nm rm zm om
    have E2 := hproper p2 k2.continuousOn n2 r2 z2 o2
    have Eb := hproper b bc bi br (by rw [b0]; simp) (by rw [b1]; exact o1)
    have Ec := hproper c cc ci cr (by rw [c0]; simp) (by rw [c1]; exact o2)
    have selfU : ∀ f : ℝ → ℂ, IGBlueprint.Lib.N29_1.ProperLine f → range f ⊆ closure (IGBlueprint.Lib.N29_1.upSet f) :=
      fun f hf => hf.subset_closure_sides.trans inter_subset_left
    have selfD : ∀ f : ℝ → ℂ, IGBlueprint.Lib.N29_1.ProperLine f → range f ⊆ closure (IGBlueprint.Lib.N29_1.downSet f) :=
      fun f hf => hf.subset_closure_sides.trans inter_subset_right
    have B1 : IGBlueprint.Lib.N29_5Fin.Below (E p1) (E b) := by
      refine IGBlueprint.Lib.N29_5Fin.below_of_up E1 Eb (hrange _ b p1 t1 h0 h1 b0 b1 bim ht1 ?_ ?_ ?_)
      · intro y hy z hz hi
        rw [u1] at hy
        exact (hleft p1 E1 (fun s hs => (r1 s hs).1) z1 z hz).2 (by rw [hi]; exact i1.trans hy.1)
      · exact fun s hs => selfU _ E1 ((hinE p1).1 s hs)
      · exact fun r hr => selfU _ E1 ((hinE p1).2 r hr)
    have C2 : IGBlueprint.Lib.N29_5Fin.Below (E c) (E p2) := by
      refine IGBlueprint.Lib.N29_5Fin.below_of_down Ec E2 (hrange _ c p2 t2 h0 h2 c0 c1 cim ht2 ?_ ?_ ?_)
      · intro y hy z hz hi
        rw [u2] at hy
        exact (hleft p2 E2 (fun s hs => (r2 s hs).1) z2 z hz).1 (by rw [hi]; exact hy.2.trans i4)
      · exact fun s hs => selfD _ E2 ((hinE p2).1 s hs)
      · exact fun r hr => selfD _ E2 ((hinE p2).2 r hr)
    have Bm : IGBlueprint.Lib.N29_5Fin.Below (E b) (E m) := by
      have D : range (E p1) ⊆ closure (IGBlueprint.Lib.N29_1.downSet (E m)) := (selfD _ E1).trans (closure_mono l1.1)
      refine IGBlueprint.Lib.N29_5Fin.below_of_down Eb Em (hrange _ b p1 t1 h0 h1 b0 b1 bim ht1 ?_ ?_ ?_)
      · intro y hy z hz hi
        rw [u1] at hy
        exact (hleft m Em (fun s hs => (rm s hs).1) zm z hz).1 (by rw [hi, ← hh0]; exact hy.2)
      · exact fun s hs => D ((hinE p1).1 s hs)
      · exact fun r hr => D ((hinE p1).2 r hr)
    have mC : IGBlueprint.Lib.N29_5Fin.Below (E m) (E c) := by
      have D : range (E p2) ⊆ closure (IGBlueprint.Lib.N29_1.upSet (E m)) := (selfU _ E2).trans (closure_mono l2.2)
      refine IGBlueprint.Lib.N29_5Fin.below_of_up Em Ec (hrange _ c p2 t2 h0 h2 c0 c1 cim ht2 ?_ ?_ ?_)
      · intro y hy z hz hi
        rw [u2] at hy
        exact (hleft m Em (fun s hs => (rm s hs).1) zm z hz).2 (by rw [hi, ← hh0]; exact hy.1)
      · exact fun s hs => D ((hinE p2).1 s hs)
      · exact fun r hr => D ((hinE p2).2 r hr)
    exact ⟨b, c, bc, bi, cc, ci, br, cr, blt, clt, by rw [b0]; simp, by rw [b0, c0], by rw [b1]; exact o1,
      c1, b1, bim, cim, fun z hz => ⟨B1.2 hz.1, C2.1 hz.2⟩, Bm.trans mC⟩
  -- The held path and its translates.
  have hfd := hsep
  have a0 : value (A.run 0) = ((if j then I.force else I.driver : ℝ) : ℂ) * Complex.I := by
    show value A.start = _
    rw [hAf.2.1]; rfl
  have htr : ∀ Y : Curve, (∀ t, Y.run t = pt (value (Y.run t))) →
      Y.trace = pt '' ((fun t => value (Y.run t)) '' Icc 0 1) := by
    intro Y h
    rw [image_image]
    exact image_congr fun t _ => h t
  have hsegtr : ∀ x y : ℝ, ((linePiece x y).map (atInfinity (fun z => z * Complex.I))).trace =
      pt '' ((fun r : ℝ => (r : ℂ) * Complex.I) '' uIcc x y) := by
    intro x y
    have lc : Continuous fun t : ℝ => realPt (x + t * (y - x)) :=
      OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))
    have h : (linePiece x y).trace = (fun t : ℝ => realPt (x + t * (y - x))) '' unitInterval :=
      IGBlueprint.Lib.N30_2Trace.trace_ofFun lc.continuousOn
    rw [IGBlueprint.Lib.N30_2Trace.trace_map _ Piece.mulI_cont, h, ← segment_eq_uIcc, segment_eq_image',
      image_image, image_image, image_image]
    rfl
  have hrc : ∀ d d' : ℝ → ℂ, d '' Icc 0 1 = d' '' Icc 0 1 → d 0 = d' 0 → d 1 = d' 1 →
      range (E d) ⊆ range (E d') := by
    rintro d d' him h0 h1 _ ⟨u, rfl⟩
    rcases lt_or_ge u 0 with hu | hu
    · exact ⟨u, by rw [hE, hE, if_pos hu, if_pos hu, h0]⟩
    rcases le_or_gt u 1 with hu' | hu'
    · have : d u ∈ d' '' Icc 0 1 := him ▸ ⟨u, ⟨hu, hu'⟩, rfl⟩
      obtain ⟨s, hs, e⟩ := this
      refine ⟨s, ?_⟩
      rw [hE, hE, if_neg (not_lt.2 hs.1), if_pos hs.2, if_neg (not_lt.2 hu), if_pos hu', e]
    · exact ⟨u, by rw [hE, hE, if_neg (not_lt.2 hu), if_neg (not_le.2 hu'), if_neg (not_lt.2 hu),
        if_neg (not_le.2 hu'), h1]⟩
  have hsides : ∀ f g : ℝ → ℂ, range f = range g →
      IGBlueprint.Lib.N29_1.upSet f = IGBlueprint.Lib.N29_1.upSet g ∧
      IGBlueprint.Lib.N29_1.downSet f = IGBlueprint.Lib.N29_1.downSet g := by
    intro f g h
    unfold IGBlueprint.Lib.N29_1.upSet IGBlueprint.Lib.N29_1.downSet
    rw [h]; exact ⟨rfl, rfl⟩
  have hlift : ∀ k : ℤ, Pth (fun t => value ((IGBlueprint.AnnularCut.liftShift A k).run t)) ∧ (IGBlueprint.AnnularCut.liftShift A k).Simple ∧
      (IGBlueprint.AnnularCut.liftShift A k).start = pt (deck k (value (A.run 0))) ∧
      (IGBlueprint.AnnularCut.liftShift A k).finish = pt (deck k (value (A.run 1))) ∧
      (∀ t, (IGBlueprint.AnnularCut.liftShift A k).run t = pt (value ((IGBlueprint.AnnularCut.liftShift A k).run t))) ∧
      (fun t => value ((IGBlueprint.AnnularCut.liftShift A k).run t)) '' Icc 0 1 = (deck k ∘ fun t => value (A.run t)) '' Icc 0 1 ∧
      range (E (fun t => value ((IGBlueprint.AnnularCut.liftShift A k).run t))) = range (E (deck k ∘ fun t => value (A.run t))) := by
    intro k
    obtain ⟨B, hB⟩ : ∃ B, B = IGBlueprint.AnnularCut.liftShift A k := ⟨_, rfl⟩
    rw [← hB]
    have hBm : B = A.map (atInfinity (deck k)) := hB
    have Btr : B.trace = pt '' ((deck k ∘ fun t => value (A.run t)) '' Icc 0 1) := by
      rw [hBm, IGBlueprint.Lib.N30_2Trace.trace_map _ (Piece.deck_cont _), htr A gpv]
      simp only [image_image]
      rfl
    have Bstart : B.start = pt (deck k (value (A.run 0))) := by
      rw [hBm, Piece.start_map _ (Piece.deck_cont _), show A.start = A.run 0 from rfl, gpv 0]; rfl
    have Bfin : B.finish = pt (deck k (value (A.run 1))) := by
      rw [hBm, Piece.fin_map _ (Piece.deck_cont _), show A.finish = A.run 1 from rfl, gpv 1]; rfl
    have Bs : B.Simple := by
      rw [hBm]
      exact IGBlueprint.Lib.N59_2Fin.simple_map' isCompact_univ hAf.1 (subset_univ _)
        (Piece.deck_cont _).continuousOn (fun x _ y _ e => Piece.deck_inj _ e)
    have Bp : pole ∉ B.trace := by
      rw [Btr]
      rintro ⟨z, -, e⟩
      exact OnePoint.coe_ne_infty _ e
    have Bend : B.finish ∈ I.oneEdge := by
      rw [Bfin]
      exact ⟨_, show (deck k (value (A.run 1))).re = I.modulus by simpa [deck] using g1, rfl⟩
    have Bcl : B.trace ⊆ closure I.strip := by
      rw [Btr]
      rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      have hz : deck k (value (A.run t)) ∈ closure I.openStrip := by
        rw [hcls]
        show (deck k (value (A.run t))).re ∈ Icc 0 I.modulus
        simpa [deck] using gre t ht
      exact image_closure_subset_closure_image pcont ⟨_, hz, rfl⟩
    have Bft : B.firstTime I.oneEdge = 1 := by
      have hbd : BddBelow (insert 1 {t ∈ unitInterval | B.run t ∈ I.oneEdge}) :=
        ⟨0, by rintro s (rfl | ⟨hs, -⟩); exacts [zero_le_one, hs.1]⟩
      unfold Curve.firstTime
      refine le_antisymm (csInf_le hbd (mem_insert _ _)) (le_csInf ⟨1, mem_insert _ _⟩ ?_)
      rintro t (rfl | ⟨ht, hmem⟩)
      · exact le_rfl
      have h1 : B.run t ∈ pt '' ((deck k ∘ fun t => value (A.run t)) '' Icc 0 1) := Btr ▸ ⟨t, ht, rfl⟩
      obtain ⟨_, ⟨s, hs, rfl⟩, e⟩ := h1
      obtain ⟨z, hz, ez⟩ := hmem
      have hz' : z.re = I.modulus := hz
      have e2 : z = deck k (value (A.run s)) := pinj (ez.trans e.symm)
      rw [e2] at hz'
      have hre : (value (A.run s)).re = I.modulus := by simpa [deck] using hz'
      have s1 : s = 1 := by
        by_contra hne
        exact absurd hre (glt s ⟨hs.1, lt_of_le_of_ne hs.2 hne⟩).ne
      have e3 : B.run t = B.run 1 := by
        rw [← e, s1, show B.run 1 = B.finish from rfl, Bfin]; rfl
      exact (Bs ht ⟨zero_le_one, le_rfl⟩ e3).ge
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hheld B Bs Bend Bcl Bft Bp
    have Bim : (fun t => value (B.run t)) '' Icc 0 1 = (deck k ∘ fun t => value (A.run t)) '' Icc 0 1 :=
      pinj.image_injective ((htr B q6).symm.trans Btr)
    have v0 : value (B.run 0) = deck k (value (A.run 0)) := by
      rw [show B.run 0 = B.start from rfl, Bstart]; rfl
    have v1 : value (B.run 1) = deck k (value (A.run 1)) := by
      rw [show B.run 1 = B.finish from rfl, Bfin]; rfl
    refine ⟨⟨q1, q2, q3, q4, ?_, q5⟩, Bs, Bstart, Bfin, q6, Bim,
      Subset.antisymm (hrc _ _ Bim v0 v1) (hrc _ _ Bim.symm v0.symm v1.symm)⟩
    show (value (B.run 0)).re = 0
    rw [v0]
    simp [deck, a0]
  have hlow : ∀ (Y Z : Curve) (k l : ℤ), ((I.extendedLine Y).translate k).lower ((I.extendedLine Z).translate l) →
      IGBlueprint.Lib.N29_5Fin.Below (E (deck k ∘ fun t => value (Y.run t))) (E (deck l ∘ fun t => value (Z.run t))) := by
    intro Y Z k l h
    have e : ∀ (Y : Curve) (k : ℤ), ((I.extendedLine Y).translate k).pos = E (deck k ∘ fun t => value (Y.run t)) := by
      intro Y k
      rw [← hdeck, ← hext]; rfl
    have h1 := h.1
    have h2 := h.2.1
    unfold Passage.below at h1
    unfold Passage.above at h2
    rw [e, e] at h1 h2
    exact ⟨h1, h2⟩
  have d0 : ∀ f : ℝ → ℂ, deck 0 ∘ f = f := fun f => funext fun t => by simp [deck]
  have Xf := hcomp _ hX (!j) X (by cases j <;> rfl)
  obtain ⟨mc, mi, mre, mlt, m1, -⟩ := hheld X Xf.1 Xf.2.2.1 Xf.2.2.2.1 Xf.2.2.2.2.1 Xf.2.2.2.2.2
  have x0 : value (X.run 0) = ((if (!j) then I.force else I.driver : ℝ) : ℂ) * Complex.I := by
    show value X.start = _
    rw [Xf.2.1]; rfl
  have PA : Pth (fun t => value (A.run t)) :=
    ⟨gc, gi, gre, glt, by show (value (A.run 0)).re = 0; rw [a0]; simp, g1⟩
  have PX : Pth (fun t => value (X.run t)) :=
    ⟨mc, mi, mre, mlt, by show (value (X.run 0)).re = 0; rw [x0]; simp, m1⟩
  have hshift : ∀ r : ℝ, (fun s : ℝ => r + (1 - r) * s) '' Icc 0 1 = segment ℝ r 1 := by
    intro r
    rw [segment_eq_image']
    exact image_congr fun s _ => by simp only [smul_eq_mul]; ring
  -- The two pieces, parametrised in the plane.
  have key : ∃ b c : ℝ → ℂ,
      ContinuousOn b (Icc 0 1) ∧ InjOn b (Icc 0 1) ∧ ContinuousOn c (Icc 0 1) ∧ InjOn c (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (b t).re ∈ Icc 0 I.modulus) ∧ (∀ t ∈ Icc (0 : ℝ) 1, (c t).re ∈ Icc 0 I.modulus) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, (b t).re < I.modulus) ∧ (∀ t ∈ Ico (0 : ℝ) 1, (c t).re < I.modulus) ∧
      (b 0).re = 0 ∧ b 0 = c 0 ∧ (b 1).re = I.modulus ∧ c 1 = b 1 + (fullTurn : ℂ) * Complex.I ∧
      (∃ k : ℤ, b 1 = deck k (value A.finish)) ∧
      (I.pieces A (!j)).1.trace = pt '' (b '' Icc 0 1) ∧ (I.pieces A (!j)).2.trace = pt '' (c '' Icc 0 1) ∧
      IGBlueprint.Lib.N29_1.upSet (E b) ∩ IGBlueprint.Lib.N29_1.downSet (E c) ⊆ I.gap A (!j) ∧
      IGBlueprint.Lib.N29_5Fin.Below (E b) (E c) := by
    cases j
    · change I.ordered (A, X) at hX
      change value (A.run 0) = (I.driver : ℂ) * Complex.I at a0
      change value (X.run 0) = (I.force : ℂ) * Complex.I at x0
      obtain ⟨PC, Cs, Cst, Cfin, Cpv, Cim, Crg⟩ := hlift 1
      have o := hX.2.2 0
      have l1 := hlow A X 0 0 o.1
      have l2 := hlow X A 0 (0 + 1) o.2.1
      rw [d0, d0] at l1
      rw [d0, zero_add] at l2
      replace l2 : IGBlueprint.Lib.N29_5Fin.Below (E fun t => value (X.run t))
          (E fun t => value ((IGBlueprint.AnnularCut.liftShift A 1).run t)) := by
        unfold IGBlueprint.Lib.N29_5Fin.Below at l2 ⊢
        rw [(hsides _ _ Crg).1, (hsides _ _ Crg).2]; exact l2
      have c0 : value ((IGBlueprint.AnnularCut.liftShift A 1).run 0) = ((I.driver + fullTurn : ℝ) : ℂ) * Complex.I := by
        rw [show (IGBlueprint.AnnularCut.liftShift A 1).run 0 = (IGBlueprint.AnnularCut.liftShift A 1).start from rfl, Cst, a0]
        show deck 1 ((I.driver : ℂ) * Complex.I) = _
        simp only [deck]; push_cast; ring
      have haxis : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ y ∈ Icc (I.force - fullTurn) I.force,
          value (A.run s) ≠ (y : ℂ) * Complex.I := by
        intro s hs y hy h
        have e : A.run s = pt ((y : ℂ) * Complex.I) := by rw [gpv s, h]
        have m1 : A.run s ∈ A.trace \ {A.start} := by
          refine ⟨⟨s, ⟨hs.1.le, hs.2⟩, rfl⟩, fun h0 => ?_⟩
          exact hs.1.ne' (hAf.1 ⟨hs.1.le, hs.2⟩ ⟨le_rfl, zero_le_one⟩ h0)
        exact Set.disjoint_left.1 hX.2.1 m1 ⟨_, ⟨y, hy, rfl⟩, e.symm⟩
      obtain ⟨b, c, bc, bi, cc, ci, br, cr, blt, clt, z0, bc0, o1, c1, b1, bim, cim, hsub, hbel⟩ :=
        bentk (fun t => value (A.run t)) (fun t => value (X.run t)) (fun t => value ((IGBlueprint.AnnularCut.liftShift A 1).run t))
          0 0 I.driver (I.driver + fullTurn) PA PX PC l1 l2 ⟨le_rfl, zero_lt_one⟩ ⟨le_rfl, zero_lt_one⟩
          a0 c0 (by simp [a0]) (by simp [x0]; linarith [hfd.1]) (by simp [x0]; linarith [hfd.2])
          (by simp [c0])
          (by
            intro s hs y hy
            simp [x0] at hy
            exact haxis s hs y ⟨by linarith [hy.1, hfd.2], hy.2⟩)
          (by
            intro s hs y hy h
            simp [x0] at hy
            have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
            have : value ((IGBlueprint.AnnularCut.liftShift A 1).run s) ∈ (deck 1 ∘ fun t => value (A.run t)) '' Icc 0 1 :=
              Cim ▸ ⟨s, hsI, rfl⟩
            obtain ⟨r, hr, e⟩ := this
            have r0 : r ≠ 0 := by
              intro h0
              have e2 : value ((IGBlueprint.AnnularCut.liftShift A 1).run s) = value ((IGBlueprint.AnnularCut.liftShift A 1).run 0) := by
                rw [← e, h0, show (IGBlueprint.AnnularCut.liftShift A 1).run 0 = (IGBlueprint.AnnularCut.liftShift A 1).start from rfl, Cst]; rfl
              exact hs.1.ne' (PC.2.1 hsI ⟨le_rfl, zero_le_one⟩ e2)
            refine haxis r ⟨lt_of_le_of_ne hr.1 r0.symm, hr.2⟩ (y - fullTurn)
              ⟨by linarith [hy.1], by linarith [hy.2, hfd.1]⟩ ?_
            have e3 : deck 1 (value (A.run r)) = (y : ℂ) * Complex.I := e.trans h
            simp only [deck] at e3
            push_cast at e3 ⊢
            linear_combination e3)
      simp only [x0] at bim cim
      rw [show ((I.force : ℂ) * Complex.I).im = I.force by simp] at bim cim
      have j1 : ((linePiece I.force I.driver).map (atInfinity (fun z => z * Complex.I))).finish = A.start := by
        rw [Piece.seg_finish, hAf.2.1]; rfl
      have j2 : ((linePiece I.force (I.driver + fullTurn)).map (atInfinity (fun z => z * Complex.I))).finish =
          (IGBlueprint.AnnularCut.liftShift A 1).start := by
        rw [Piece.seg_finish, show (IGBlueprint.AnnularCut.liftShift A 1).start = (IGBlueprint.AnnularCut.liftShift A 1).run 0 from rfl, Cpv 0, c0]
      simp only [sub_zero, one_mul, zero_add] at bim cim
      have c1e : c 1 = b 1 + (fullTurn : ℂ) * Complex.I := by
        rw [c1, b1]
        show value ((IGBlueprint.AnnularCut.liftShift A 1).run 1) = value (A.run 1) + _
        rw [show (IGBlueprint.AnnularCut.liftShift A 1).run 1 = (IGBlueprint.AnnularCut.liftShift A 1).finish from rfl, Cfin]
        show deck 1 (value (A.run 1)) = _
        simp [deck]
      refine ⟨b, c, bc, bi, cc, ci, br, cr, blt, clt, z0, bc0, o1, c1e, ⟨0, ?_⟩, ?_, ?_, ?_, hbel⟩
      · rw [b1]; simp [deck]; rfl
      · show (((linePiece I.force I.driver).map (atInfinity (fun z => z * Complex.I))).join A).trace = _
        rw [IGBlueprint.Lib.N42_1JoinGeometry.trace_join j1, hsegtr, htr A gpv, bim, image_union]
      · show (((linePiece I.force (I.driver + fullTurn)).map (atInfinity (fun z => z * Complex.I))).join
          (IGBlueprint.AnnularCut.liftShift A 1)).trace = _
        rw [IGBlueprint.Lib.N42_1JoinGeometry.trace_join j2, hsegtr, htr _ Cpv, cim, image_union]
      · intro z hz
        have h := hsub hz
        refine ⟨?_, ?_⟩
        · show z ∈ IGBlueprint.Lib.N29_1.upSet (I.extendedLine A).pos
          rw [hext]; exact h.1
        · show z ∈ IGBlueprint.Lib.N29_1.downSet (deck 1 ∘ (I.extendedLine A).pos)
          rw [hext, hdeck, ← (hsides _ _ Crg).2]; exact h.2
    · change I.ordered (X, A) at hX
      change value (A.run 0) = (I.force : ℂ) * Complex.I at a0
      change value (X.run 0) = (I.driver : ℂ) * Complex.I at x0
      obtain ⟨PB, Bs, Bst, Bfin, Bpv, Bim, Brg⟩ := hlift (-1)
      obtain ⟨B, hB⟩ : ∃ B, B = IGBlueprint.AnnularCut.liftShift A (-1) := ⟨_, rfl⟩
      rw [← hB] at PB Bs Bst Bfin Bpv Bim Brg
      have o0 := hX.2.2 0
      have om1 := hX.2.2 (-1)
      have l1 := hlow A X (-1) (-1 + 1) om1.2.1
      have l2 := hlow X A 0 0 o0.1
      rw [show (-1 : ℤ) + 1 = 0 by norm_num, d0] at l1
      rw [d0, d0] at l2
      replace l1 : IGBlueprint.Lib.N29_5Fin.Below (E fun t => value (B.run t)) (E fun t => value (X.run t)) := by
        unfold IGBlueprint.Lib.N29_5Fin.Below at l1 ⊢
        rw [(hsides _ _ Brg).1, (hsides _ _ Brg).2]; exact l1
      have contI : Continuous fun y : ℝ => pt ((y : ℂ) * Complex.I) :=
        pcont.comp (by fun_prop)
      obtain ⟨u, hu⟩ : ∃ u, u = I.nearestBase A .right := ⟨_, rfl⟩
      obtain ⟨v, hv⟩ : ∃ v, v = I.nearestBase A .left := ⟨_, rfl⟩
      have hus : u = sSup {y ∈ Icc (I.force - fullTurn) I.driver | pt (y * Complex.I) ∈ B.trace} := by
        rw [hu, hB]; exact if_pos rfl
      have hvs : v = sInf {y ∈ Icc I.driver I.force | pt (y * Complex.I) ∈ A.trace} := by
        rw [hv]; exact if_neg (by simp)
      have umem : u ∈ {y ∈ Icc (I.force - fullTurn) I.driver | pt (y * Complex.I) ∈ B.trace} := by
        rw [hus]
        refine IsClosed.csSup_mem (isClosed_Icc.inter ((Piece.trace_closed B).preimage contI)) ?_
          ⟨I.driver, fun y hy => hy.1.2⟩
        refine ⟨I.force - fullTurn, ⟨le_rfl, by linarith [hfd.2]⟩, ?_⟩
        have e : pt (((I.force - fullTurn : ℝ) : ℂ) * Complex.I) = B.run 0 := by
          rw [show B.run 0 = B.start from rfl, Bst, a0]
          congr 1
          simp only [deck]; push_cast; ring
        rw [e]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
      have vmem : v ∈ {y ∈ Icc I.driver I.force | pt (y * Complex.I) ∈ A.trace} := by
        rw [hvs]
        refine IsClosed.csInf_mem (isClosed_Icc.inter ((Piece.trace_closed A).preimage contI)) ?_
          ⟨I.driver, fun y hy => hy.1.1⟩
        refine ⟨I.force, ⟨by linarith [hfd.1], le_rfl⟩, ?_⟩
        have e : pt ((I.force : ℂ) * Complex.I) = A.run 0 := by rw [gpv 0, a0]
        rw [e]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
      have hopen : ∀ (k : ℤ) (r : ℝ), r ∈ Icc (0 : ℝ) 1 →
          value (A.run r) ≠ deck k ((I.driver : ℂ) * Complex.I) ∨ deck k ((I.driver : ℂ) * Complex.I) = value (A.run 0) := by
        intro k r hr
        by_cases h : value (A.run r) = deck k ((I.driver : ℂ) * Complex.I)
        swap; exact Or.inl h
        right
        have r1 : r ≠ 1 := by
          intro h1
          have := congrArg Complex.re h
          rw [h1, g1] at this
          simp [deck] at this
          linarith
        rcases hr.1.lt_or_eq with h0 | h0
        · exfalso
          refine (hX.1 true).2.2.2.2.2 k false ⟨r, ⟨h0, lt_of_le_of_ne hr.2 r1⟩, ?_⟩
          show A.run r = _
          rw [gpv r, h]; rfl
        · rw [← h, ← h0]
      have udr : u < I.driver := by
        refine lt_of_le_of_ne umem.1.2 fun h => ?_
        have h1 : pt ((u : ℂ) * Complex.I) ∈ pt '' ((fun t => value (B.run t)) '' Icc 0 1) :=
          htr B Bpv ▸ umem.2
        rw [Bim, h] at h1
        obtain ⟨_, ⟨r, hr, rfl⟩, e⟩ := h1
        have e1 : value (A.run r) = deck 1 ((I.driver : ℂ) * Complex.I) := by
          have e0 := pinj e
          simp only [Function.comp_apply, deck] at e0 ⊢
          push_cast at e0 ⊢
          linear_combination e0
        rcases hopen 1 r hr with h2 | h2
        · exact h2 e1
        · have := congrArg Complex.im h2
          rw [a0] at this
          simp [deck] at this
          linarith [hfd.2]
      have dv : I.driver < v := by
        refine lt_of_le_of_ne vmem.1.1 fun h => ?_
        have h1 : pt ((v : ℂ) * Complex.I) ∈ pt '' ((fun t => value (A.run t)) '' Icc 0 1) := htr A gpv ▸ vmem.2
        rw [← h] at h1
        obtain ⟨_, ⟨r, hr, rfl⟩, e⟩ := h1
        have e1 : value (A.run r) = deck 0 ((I.driver : ℂ) * Complex.I) := by
          have e0 : value (A.run r) = (I.driver : ℂ) * Complex.I := pinj e
          rw [e0]; simp [deck]
        rcases hopen 0 r hr with h2 | h2
        · exact h2 e1
        · have := congrArg Complex.im h2
          rw [a0] at this
          simp [deck] at this
          linarith [hfd.1]
      have finB : B.finish ∈ B.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
      have fa := IGBlueprint.Lib.N17_2Step.firstTime_spec umem.2
      have fb := IGBlueprint.Lib.N17_2Step.firstTime_spec finB
      have fv := IGBlueprint.Lib.N17_2Step.firstTime_spec vmem.2
      have finA : A.finish ∈ A.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
      have fw := IGBlueprint.Lib.N17_2Step.firstTime_spec finA
      have b1' : B.firstTime {B.finish} = 1 := Bs fb.1 ⟨zero_le_one, le_rfl⟩ fb.2
      have a1' : A.firstTime {A.finish} = 1 := hAf.1 fw.1 ⟨zero_le_one, le_rfl⟩ fw.2
      obtain ⟨t1, ht1⟩ : ∃ t, t = B.firstTime {pt ((u : ℂ) * Complex.I)} := ⟨_, rfl⟩
      obtain ⟨t2, ht2⟩ : ∃ t, t = A.firstTime {pt ((v : ℂ) * Complex.I)} := ⟨_, rfl⟩
      rw [← ht1] at fa
      rw [← ht2] at fv
      have r1 : B.run t1 = pt ((u : ℂ) * Complex.I) := fa.2
      have r2 : A.run t2 = pt ((v : ℂ) * Complex.I) := fv.2
      have w1 : value (B.run t1) = (u : ℂ) * Complex.I := by rw [r1]; rfl
      have w2 : value (A.run t2) = (v : ℂ) * Complex.I := by rw [r2]; rfl
      have t11 : t1 < 1 := by
        refine lt_of_le_of_ne fa.1.2 fun h => ?_
        have : (value (B.run 1)).re = I.modulus := PB.2.2.2.2.2
        rw [show (value (B.run 1)) = (u : ℂ) * Complex.I by rw [← h]; exact w1] at this
        simp at this
        linarith
      have t21 : t2 < 1 := by
        refine lt_of_le_of_ne fv.1.2 fun h => ?_
        have : (value (A.run 1)).re = I.modulus := g1
        rw [show (value (A.run 1)) = (v : ℂ) * Complex.I by rw [← h]; exact w2] at this
        simp at this
        linarith
      have p10 : value (B.run 0) = ((I.force - fullTurn : ℝ) : ℂ) * Complex.I := by
        rw [show B.run 0 = B.start from rfl, Bst, a0]
        show deck (-1) ((I.force : ℂ) * Complex.I) = _
        simp only [deck]; push_cast; ring
      obtain ⟨b, c, bc, bi, cc, ci, br, cr, blt, clt, z0, bc0, o1, c1, b1, bim, cim, hsub, hbel⟩ :=
        bentk (fun t => value (B.run t)) (fun t => value (X.run t)) (fun t => value (A.run t))
          t1 t2 u v PB PX PA l1 l2 ⟨fa.1.1, t11⟩ ⟨fv.1.1, t21⟩ w1 w2
          (by simp [p10]; linarith [umem.1.1]) (by simp [x0]; exact udr) (by simp [x0]; exact dv)
          (by simp [a0]; exact vmem.1.2)
          (by
            intro s hs y hy h
            simp [x0] at hy
            have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨fa.1.1.trans hs.1.le, hs.2⟩
            have ymem : y ∈ {y ∈ Icc (I.force - fullTurn) I.driver | pt (y * Complex.I) ∈ B.trace} := by
              refine ⟨⟨umem.1.1.trans hy.1, hy.2⟩, ⟨s, hsI, ?_⟩⟩
              rw [Bpv s]; exact congrArg pt h
            have yu : y ≤ u := by
              rw [hus]; exact le_csSup ⟨I.driver, fun y hy => hy.1.2⟩ ymem
            have e : B.run s = B.run t1 := by
              rw [r1, Bpv s, le_antisymm hy.1 yu]; exact congrArg pt h
            exact hs.1.ne' (Bs hsI fa.1 e))
          (by
            intro s hs y hy h
            simp [x0] at hy
            have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨fv.1.1.trans hs.1.le, hs.2⟩
            have ymem : y ∈ {y ∈ Icc I.driver I.force | pt (y * Complex.I) ∈ A.trace} := by
              refine ⟨⟨hy.1, hy.2.trans vmem.1.2⟩, ⟨s, hsI, ?_⟩⟩
              rw [gpv s]; exact congrArg pt h
            have vy : v ≤ y := by
              rw [hvs]; exact csInf_le ⟨I.driver, fun y hy => hy.1.1⟩ ymem
            have e : A.run s = A.run t2 := by
              rw [r2, gpv s, le_antisymm vy hy.2]; exact congrArg pt h
            exact hs.1.ne' (hAf.1 hsI fv.1 e))
      rw [show (value (X.run 0)).im = I.driver by rw [x0]; simp] at bim cim
      have e1 : B.between (pt ((u : ℂ) * Complex.I)) B.finish = B.part t1 1 := by
        show B.part (B.firstTime _) (B.firstTime _) = _
        rw [b1', ← ht1]
      have e2 : A.between (pt ((v : ℂ) * Complex.I)) A.finish = A.part t2 1 := by
        show A.part (A.firstTime _) (A.firstTime _) = _
        rw [a1', ← ht2]
      have j1 : ((linePiece I.driver u).map (atInfinity (fun z => z * Complex.I))).finish =
          (B.part t1 1).start := by
        rw [Piece.seg_finish, ← e1]
        exact (Piece.betw_spec B umem.2 finB).2.symm
      have j2 : ((linePiece I.driver v).map (atInfinity (fun z => z * Complex.I))).finish =
          (A.part t2 1).start := by
        rw [Piece.seg_finish, ← e2]
        exact (Piece.betw_spec A vmem.2 finA).2.symm
      have parttr : ∀ (Y : Curve), (∀ t, Y.run t = pt (value (Y.run t))) → ∀ r ∈ Icc (0 : ℝ) 1,
          (Y.part r 1).trace = pt '' ((fun s => value (Y.run (r + (1 - r) * s))) '' Icc 0 1) := by
        intro Y h r hr
        rw [IGBlueprint.Lib.N15_1.trace_part Y hr.1 hr.2 le_rfl, ← segment_eq_Icc hr.2, ← hshift,
          image_image, image_image]
        exact image_congr fun s _ => h _
      have c1e : c 1 = b 1 + (fullTurn : ℂ) * Complex.I := by
        rw [c1, b1]
        show value (A.run 1) = value (B.run 1) + _
        rw [show B.run 1 = B.finish from rfl, Bfin]
        show _ = deck (-1) (value (A.run 1)) + _
        simp only [deck]; push_cast; ring
      refine ⟨b, c, bc, bi, cc, ci, br, cr, blt, clt, z0, bc0, o1, c1e, ⟨-1, ?_⟩, ?_, ?_, ?_, hbel⟩
      · rw [b1]
        show value (B.run 1) = _
        rw [show B.run 1 = B.finish from rfl, Bfin]; rfl
      · have ep : (I.pieces A (!true)).1 = ((linePiece I.driver u).map (atInfinity (fun z => z * Complex.I))).join
            (B.between (pt ((u : ℂ) * Complex.I)) B.finish) := by rw [hu, hB]; rfl
        rw [ep, e1, IGBlueprint.Lib.N42_1JoinGeometry.trace_join j1, hsegtr, parttr B Bpv t1 fa.1, bim,
          image_union]
      · have ep : (I.pieces A (!true)).2 = ((linePiece I.driver v).map (atInfinity (fun z => z * Complex.I))).join
            (A.between (pt ((v : ℂ) * Complex.I)) A.finish) := by rw [hv]; rfl
        rw [ep, e2, IGBlueprint.Lib.N42_1JoinGeometry.trace_join j2, hsegtr, parttr A gpv t2 fv.1, cim,
          image_union]
      · intro z hz
        have h := hsub hz
        refine ⟨?_, ?_⟩
        · show z ∈ IGBlueprint.Lib.N29_1.upSet (deck (-1) ∘ (I.extendedLine A).pos)
          rw [hext, hdeck, ← (hsides _ _ Brg).1]; exact h.1
        · show z ∈ IGBlueprint.Lib.N29_1.downSet (I.extendedLine A).pos
          rw [hext]; exact h.2
  -- The chamber between two pieces which reaches the outer edge between their ends.
  have core : ∀ (b c : ℝ → ℂ) (y' : ℝ),
      ContinuousOn b (Icc 0 1) → InjOn b (Icc 0 1) → ContinuousOn c (Icc 0 1) → InjOn c (Icc 0 1) →
      (∀ t ∈ Icc (0 : ℝ) 1, (b t).re ∈ Icc 0 I.modulus) → (∀ t ∈ Icc (0 : ℝ) 1, (c t).re ∈ Icc 0 I.modulus) →
      (∀ t ∈ Ico (0 : ℝ) 1, (b t).re < I.modulus) → (∀ t ∈ Ico (0 : ℝ) 1, (c t).re < I.modulus) →
      (b 0).re = 0 → b 0 = c 0 → (b 1).re = I.modulus → (c 1).re = I.modulus →
      (b 1).im < y' → y' < (c 1).im → IGBlueprint.Lib.N29_5Fin.Below (E b) (E c) →
      ∃ K : Set ℂ, ∃ σ ∈ Icc (0 : ℝ) 1, b σ ∈ c '' Icc 0 1 ∧
        (∃ z ∈ I.openStrip \ (b '' Icc 0 1 ∪ c '' Icc 0 1),
          K = connectedComponentIn (I.openStrip \ (b '' Icc 0 1 ∪ c '' Icc 0 1)) z) ∧
        (∀ᶠ w in 𝓝[I.openStrip] ((I.modulus : ℂ) + y' * Complex.I), w ∈ K) ∧
        K ⊆ IGBlueprint.Lib.N29_1.upSet (E b) ∩ IGBlueprint.Lib.N29_1.downSet (E c) ∧
        ∃ f, StripChart f (pt '' K) (pt (b σ)) (pt (b 1)) := by
    -- A piece of an injective path is an arc.
    have harcp : ∀ g : ℝ → ℂ, ContinuousOn g (Icc 0 1) → InjOn g (Icc 0 1) → ∀ a b : ℝ,
        a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a ≠ b → ∃ w, InteractingSLE.Foundations.ThetaCurve.IsArcFrom w (g a) (g b) ∧
          InteractingSLE.Foundations.ThetaCurve.arc w = g '' uIcc a b := by
      intro g hc hi a b ha hb hab
      have hm : ∀ x ∈ Icc (0 : ℝ) 1, a + x * (b - a) ∈ uIcc a b := fun x hx => by
        rw [← segment_eq_uIcc]
        exact ⟨1 - x, x, by linarith [hx.2], hx.1, by ring, by simp only [smul_eq_mul]; ring⟩
      have hs : uIcc a b ⊆ Icc (0 : ℝ) 1 := uIcc_subset_Icc ha hb
      refine ⟨fun x => g (a + x * (b - a)), ⟨hc.comp (by fun_prop) fun x hx => hs (hm x hx),
        fun x hx y hy e => ?_, by simp, by simp⟩, ?_⟩
      · have h1 := hi (hs (hm x hx)) (hs (hm y hy)) e
        have h2 : (x - y) * (b - a) = 0 := by linarith
        rcases mul_eq_zero.1 h2 with h3 | h3
        · linarith
        · exact absurd (by linarith) hab
      · ext z
        constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨_, hm x hx, rfl⟩
        · rintro ⟨r, hr, rfl⟩
          rw [← segment_eq_uIcc] at hr
          obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hr
          refine ⟨q, ⟨hq, by linarith⟩, ?_⟩
          show g _ = g _
          congr 1
          simp only [smul_eq_mul]
          rw [show p = 1 - q by linarith]; ring
    -- A point whose vertical half-line misses a Jordan curve is outside it.
    have hvert : ∀ (J : Set ℂ) (w : ℂ),
        (∀ r : ℝ, 0 ≤ r → w + ((1 * r : ℝ) : ℂ) * Complex.I ∉ J) → w ∈ InteractingSLE.WangWu.jordanOut J := by
      intro J w h
      have h1 := InteractingSLE.Foundations.ThetaCurve.subset_jordanOut_of_not_isBounded (J := J)
        (S := (fun r : ℝ => w + ((1 * r : ℝ) : ℂ) * Complex.I) '' Ici 0)
        (isPreconnected_Ici.image _ (by fun_prop)) (by rintro _ ⟨r, hr, rfl⟩; exact h r hr) ?_
      · exact h1 ⟨0, self_mem_Ici, by simp⟩
      · intro hb
        obtain ⟨M, hM⟩ := hb.exists_norm_le
        have h0 : 0 ≤ M := (norm_nonneg _).trans (hM w ⟨(0 : ℝ), self_mem_Ici, by simp⟩)
        have h2 := hM _ ⟨M + ‖w‖ + 1, show (0 : ℝ) ≤ _ by positivity, rfl⟩
        have h3 : ‖((1 * (M + ‖w‖ + 1) : ℝ) : ℂ) * Complex.I‖ = M + ‖w‖ + 1 := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, one_mul,
            abs_of_pos (by positivity)]
        have h4 := norm_sub_le (w + ((1 * (M + ‖w‖ + 1) : ℝ) : ℂ) * Complex.I) w
        dsimp only at h2
        rw [add_sub_cancel_left, h3] at h4
        linarith
    -- Two arcs which meet only at a common end form an arc.
    have hglue : ∀ (a b : ℝ → ℂ) (P Q R : ℂ), InteractingSLE.Foundations.ThetaCurve.IsArcFrom a P Q →
        InteractingSLE.Foundations.ThetaCurve.IsArcFrom b Q R →
        InteractingSLE.Foundations.ThetaCurve.arc a ∩ InteractingSLE.Foundations.ThetaCurve.arc b ⊆ {Q} →
        ∃ c, InteractingSLE.Foundations.ThetaCurve.IsArcFrom c P R ∧
          InteractingSLE.Foundations.ThetaCurve.arc c =
            InteractingSLE.Foundations.ThetaCurve.arc a ∪ InteractingSLE.Foundations.ThetaCurve.arc b := by
      intro a b P Q R ha hb h
      obtain ⟨a1, a2, a3, a4⟩ := ha
      obtain ⟨b1, b2, b3, b4⟩ := hb
      let c : ℝ → ℂ := fun t => if t ≤ 1 / 2 then a (2 * t) else b (2 * t - 1)
      have hl : ∀ t : ℝ, t ≤ 1 / 2 → c t = a (2 * t) := fun t ht => ite_eq_left ht
      have hr : ∀ t : ℝ, 1 / 2 ≤ t → c t = b (2 * t - 1) := fun t ht => by
        rcases ht.eq_or_lt with rfl | ht
        · rw [hl _ le_rfl]; norm_num [a4, b3]
        · exact ite_eq_right (not_le.2 ht)
      have ml : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) (1 / 2) → 2 * t ∈ Icc (0 : ℝ) 1 := fun ht =>
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have mr : ∀ {t : ℝ}, t ∈ Icc (1 / 2 : ℝ) 1 → 2 * t - 1 ∈ Icc (0 : ℝ) 1 := fun ht =>
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hU : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 :=
        (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
      have key : ∀ p ∈ Icc (0 : ℝ) (1 / 2), ∀ q ∈ Icc (1 / 2 : ℝ) 1, c p = c q → p = q := by
        intro p hp q hq he
        rw [hl p hp.2, hr q hq.1] at he
        have h1 : a (2 * p) = Q := h ⟨⟨_, ml hp, rfl⟩, ⟨_, mr hq, he.symm⟩⟩
        have h2 := a2 (ml hp) ⟨zero_le_one, le_rfl⟩ (h1.trans a4.symm)
        have h3 := b2 (mr hq) ⟨le_rfl, zero_le_one⟩ (he.symm.trans (h1.trans b3.symm))
        linarith
      refine ⟨c, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · rw [hU]
        refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
        · exact (a1.comp (by fun_prop) fun t ht => ml ht).congr fun t ht => hl t ht.2
        · exact (b1.comp (by fun_prop) fun t ht => mr ht).congr fun t ht => hr t ht.1
      · intro p hp q hq he
        rw [hU] at hp hq
        rcases hp with hp | hp <;> rcases hq with hq | hq
        · rw [hl p hp.2, hl q hq.2] at he
          have := a2 (ml hp) (ml hq) he; linarith
        · exact key p hp q hq he
        · exact (key q hq p hp he.symm).symm
        · rw [hr p hp.1, hr q hq.1] at he
          have := b2 (mr hp) (mr hq) he; linarith
      · rw [hl 0 (by norm_num), mul_zero, a3]
      · rw [hr 1 (by norm_num)]; norm_num [b4]
      · have e : InteractingSLE.Foundations.ThetaCurve.arc c = c '' Icc 0 (1 / 2) ∪ c '' Icc (1 / 2) 1 := by
          show c '' Icc 0 1 = _
          rw [hU, image_union]
        rw [e]
        congr 1
        · ext w; constructor
          · rintro ⟨t, ht, rfl⟩; exact ⟨_, ml ht, (hl t ht.2).symm⟩
          · rintro ⟨t, ht, rfl⟩
            exact ⟨t / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by
              rw [hl _ (by linarith [ht.2])]; congr 1; ring⟩
        · ext w; constructor
          · rintro ⟨t, ht, rfl⟩; exact ⟨_, mr ht, (hr t ht.1).symm⟩
          · rintro ⟨t, ht, rfl⟩
            exact ⟨(t + 1) / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by
              rw [hr _ (by linarith [ht.1])]; congr 1; ring⟩
    intro b c y' hbC hbI hcC hcI hbre hcre hblt hclt hb0 hbc0 hb1 hc1 hy1 hy2 hbelow
    have hc0 : (c 0).re = 0 := by rw [← hbc0]; exact hb0
    have hEb := hproper b hbC hbI hbre hb0 hb1
    have hEc := hproper c hcC hcI hcre hc0 hc1
    have eE : ∀ (d : ℝ → ℂ) (u : ℝ), u ∈ Icc (0 : ℝ) 1 → E d u = d u := fun d u h => by
      rw [hE, if_neg (not_lt.2 h.1), if_pos h.2]
    have hEm : ∀ d : ℝ → ℂ, (d 0).re = 0 → ∀ u : ℝ, u < 0 → (E d u).re = u := fun d h u hu => by
      rw [hE, if_pos hu, Complex.add_re, h, Complex.ofReal_re, zero_add]
    have hbm : ∀ s ∈ Icc (0 : ℝ) 1, (b s).re = I.modulus → s = 1 := fun s hs h => by
      by_contra hn; exact (hblt s ⟨hs.1, lt_of_le_of_ne hs.2 hn⟩).ne h
    have hcm : ∀ s ∈ Icc (0 : ℝ) 1, (c s).re = I.modulus → s = 1 := fun s hs h => by
      by_contra hn; exact (hclt s ⟨hs.1, lt_of_le_of_ne hs.2 hn⟩).ne h
    -- Contacts of the two pieces come in the same order on both.
    have hord : ∀ s t s' t' : ℝ, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → s' ∈ Icc (0 : ℝ) 1 →
        t' ∈ Icc (0 : ℝ) 1 → b s = c t → b s' = c t' → s < s' → t < t' := by
      intro s t s' t' hs ht hs' ht' h1 h2 hss
      have h1' : E b s = E c t := by rw [eE b s hs, eE c t ht, h1]
      have h2' : E b s' = E c t' := by rw [eE b s' hs', eE c t' ht', h2]
      obtain ⟨a1, ha1, rfl⟩ := IGBlueprint.Lib.N29_5Fin.exists_lt s
      obtain ⟨a2, ha2, rfl⟩ := IGBlueprint.Lib.N29_5Fin.exists_lt s'
      obtain ⟨a3, ha3, rfl⟩ := IGBlueprint.Lib.N29_5Fin.exists_lt t
      obtain ⟨a4, ha4, rfl⟩ := IGBlueprint.Lib.N29_5Fin.exists_lt t'
      have hI : ∀ {a : ℝ}, a ∈ Ioo (0 : ℝ) 1 → a ∈ Icc (0 : ℝ) 1 := fun ha => ⟨ha.1.le, ha.2.le⟩
      refine IGBlueprint.Lib.N29_5Fin.lt_strictMono ha3 ha4
        (IGBlueprint.Lib.N29_5Fin.contact_lt hEb hEc hbelow (hI ha1) (hI ha3) (hI ha2) (hI ha4) ?_ ?_ ?_)
      · rw [IGBlueprint.Lib.N29_5Fin.lineArc_mid ha1, IGBlueprint.Lib.N29_5Fin.lineArc_mid ha3, h1']
      · rw [IGBlueprint.Lib.N29_5Fin.lineArc_mid ha2, IGBlueprint.Lib.N29_5Fin.lineArc_mid ha4, h2']
      · by_contra hn
        exact absurd hss (not_lt.2 (IGBlueprint.Lib.N29_5Fin.lt_strictMono.monotoneOn ha2 ha1 (not_lt.1 hn)))
    -- The last point of the lower piece on the upper one.
    have hScl : IsClosed (Icc (0 : ℝ) 1 ∩ b ⁻¹' (c '' Icc 0 1)) :=
      hbC.preimage_isClosed_of_isClosed isClosed_Icc (isCompact_Icc.image_of_continuousOn hcC).isClosed
    obtain ⟨σ, ⟨hσI, hσC⟩, hσmax⟩ := (isCompact_Icc.of_isClosed_subset hScl inter_subset_left).exists_isGreatest
      ⟨0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, zero_le_one⟩, hbc0.symm⟩
    obtain ⟨τ, hτI, hστ⟩ := hσC
    have hmax : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, b s = c t → s ≤ σ :=
      fun s hs t ht e => hσmax ⟨hs, t, ht, e.symm⟩
    have hne1 : ∀ t ∈ Icc (0 : ℝ) 1, c t ≠ b 1 := by
      intro t ht e
      rcases eq_or_lt_of_le ht.2 with h | h
      · subst h; have := congrArg Complex.im e; linarith
      · have := hclt t ⟨ht.1, h⟩; rw [e, hb1] at this; exact lt_irrefl _ this
    have hσ1 : σ < 1 := lt_of_le_of_ne hσI.2 fun h => hne1 τ hτI (by rw [hστ, h])
    have hτ1 : τ < 1 := lt_of_le_of_ne hτI.2 fun h => by
      have := hblt σ ⟨hσI.1, hσ1⟩
      rw [← hστ, h, hc1] at this; exact lt_irrefl _ this
    -- The Jordan curve made of the two last pieces and the segment of the edge between their ends.
    have hseg : ∀ z ∈ segment ℝ (c 1) (b 1), z.re = I.modulus := by
      rintro _ ⟨α, β, -, -, hαβ, rfl⟩
      simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, hc1, hb1]
      rw [← add_mul, hαβ, one_mul]
    obtain ⟨w1, hw1, hw1a⟩ := harcp b hbC hbI σ 1 hσI ⟨zero_le_one, le_rfl⟩ hσ1.ne
    obtain ⟨w2, hw2, hw2a⟩ := harcp c hcC hcI τ 1 hτI ⟨zero_le_one, le_rfl⟩ hτ1.ne
    rw [uIcc_of_le hσI.2] at hw1a
    rw [uIcc_of_le hτI.2] at hw2a
    let l : ℝ → ℂ := AffineMap.lineMap (c 1) (b 1)
    have hw3 : InteractingSLE.Foundations.ThetaCurve.IsArcFrom l (c 1) (b 1) :=
      ⟨AffineMap.lineMap_continuous.continuousOn,
        (AffineMap.lineMap_injective ℝ (hne1 1 ⟨zero_le_one, le_rfl⟩)).injOn,
        AffineMap.lineMap_apply_zero _ _, AffineMap.lineMap_apply_one _ _⟩
    have hw3a : InteractingSLE.Foundations.ThetaCurve.arc l = segment ℝ (c 1) (b 1) :=
      (segment_eq_image_lineMap ℝ (c 1) (b 1)).symm
    obtain ⟨v, hv, hva⟩ := hglue _ _ _ _ _ hw2 hw3 (by
      rintro z ⟨hz1, hz2⟩
      rw [hw2a] at hz1
      rw [hw3a] at hz2
      obtain ⟨t, ht, rfl⟩ := hz1
      rw [hcm t ⟨hτI.1.trans ht.1, ht.2⟩ (hseg _ hz2)]
      exact mem_singleton _)
    rw [hστ] at hv
    rw [hw3a, hw2a] at hva
    have hJ := InteractingSLE.Foundations.ThetaCurve.isJordanCurve_arc_union hw1 hv (by
      rintro z ⟨hz1, hz2⟩
      rw [hw1a] at hz1
      rw [hva] at hz2
      obtain ⟨s, hs, rfl⟩ := hz1
      have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hσI.1.trans hs.1, hs.2⟩
      rcases hz2 with ⟨t, ht, e⟩ | hz2
      · rw [le_antisymm (hmax s hs' t ⟨hτI.1.trans ht.1, ht.2⟩ e.symm) hs.1]
        exact Or.inl rfl
      · rw [hbm s hs' (hseg _ hz2)]
        exact Or.inr rfl)
    rw [hw1a, hva] at hJ
    obtain ⟨Γ, hΓ⟩ : ∃ Γ : Set ℂ, Γ = b '' Icc σ 1 ∪ (c '' Icc τ 1 ∪ segment ℝ (c 1) (b 1)) := ⟨_, rfl⟩
    rw [← hΓ] at hJ
    have hΓm : ∀ z ∈ Γ, (∃ s ∈ Icc σ 1, b s = z) ∨ (∃ t ∈ Icc τ 1, c t = z) ∨ z.re = I.modulus := by
      intro z hz
      rw [hΓ] at hz
      rcases hz with hz | hz | hz
      · exact Or.inl hz
      · exact Or.inr (Or.inl hz)
      · exact Or.inr (Or.inr (hseg _ hz))
    have hΓs : ∀ z ∈ Γ, z.re ∈ Icc 0 I.modulus := by
      intro z hz
      rcases hΓm z hz with ⟨s, hs, rfl⟩ | ⟨t, ht, rfl⟩ | h
      · exact hbre s ⟨hσI.1.trans hs.1, hs.2⟩
      · exact hcre t ⟨hτI.1.trans ht.1, ht.2⟩
      · rw [h]; exact ⟨hm.le, le_rfl⟩
    -- The inside of the curve lies in the open strip.
    have hvo : ∀ x : ℂ, x.re ∉ Icc 0 I.modulus → x ∉ InteractingSLE.WangWu.jordanIn Γ := by
      intro x hx hxJ
      refine Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut Γ) hxJ
        (hvert Γ x fun r _ hr => hx ?_)
      have := hΓs _ hr
      simpa using this
    have hJs : InteractingSLE.WangWu.jordanIn Γ ⊆ I.openStrip := by
      intro x hx
      obtain ⟨ε, hε, hεJ⟩ := Metric.isOpen_iff.1 (InteractingSLE.WangWu.isOpen_jordanIn hJ) x hx
      have h1 : ∀ x' ∈ Metric.ball x ε, x'.re ∈ Icc 0 I.modulus :=
        fun x' hx' => not_not.1 fun hn => hvo x' hn (hεJ hx')
      have hl := h1 (x - ((ε / 2 : ℝ) : ℂ)) (by
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity)]; linarith)
      have hr := h1 (x + ((ε / 2 : ℝ) : ℂ)) (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity)]; linarith)
      rw [Complex.sub_re, Complex.ofReal_re] at hl
      rw [Complex.add_re, Complex.ofReal_re] at hr
      show x.re ∈ Ioo 0 I.modulus
      exact ⟨by linarith [hl.1], by linarith [hr.2]⟩
    -- The earlier parts of the two pieces lie outside the curve.
    have hcon : ∀ T : Set ℂ, IsPreconnected T → Disjoint T Γ → ∀ x ∈ T, ∀ x' ∈ T,
        x'.re ∉ Icc 0 I.modulus → x ∉ InteractingSLE.WangWu.jordanIn Γ :=
      fun T hT hd x hx x' hx' hre hxJ =>
        hvo x' hre (InteractingSLE.WangWu.IsPreconnected.subset_jordanIn hJ hT hd ⟨x, hx, hxJ⟩ hx')
    have hJB : ∀ s ∈ Icc (0 : ℝ) 1, b s ∉ InteractingSLE.WangWu.jordanIn Γ := by
      intro s hs hsJ
      rcases lt_or_ge s σ with h | h
      · refine hcon (E b '' Icc (-1) s) (isPreconnected_Icc.image _ hEb.cont.continuousOn) ?_ (b s)
          ⟨s, ⟨by linarith [hs.1], le_rfl⟩, eE b s hs⟩ (E b (-1)) ⟨-1, ⟨le_rfl, by linarith [hs.1]⟩, rfl⟩
          (by rw [hEm b hb0 (-1) (by norm_num)]; exact fun h' => by linarith [h'.1]) hsJ
        refine Set.disjoint_left.2 ?_
        rintro z ⟨u, hu, rfl⟩ hzΓ
        rcases lt_or_ge u 0 with hu0 | hu0
        · have := (hΓs _ hzΓ).1
          rw [hEm b hb0 u hu0] at this; linarith
        · have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu0, hu.2.trans hs.2⟩
          rw [eE b u hu'] at hzΓ
          rcases hΓm _ hzΓ with ⟨s', hs', e⟩ | ⟨t', ht', e⟩ | e
          · have := hbI ⟨hσI.1.trans hs'.1, hs'.2⟩ hu' e
            linarith [hs'.1, hu.2]
          · have := hord u t' σ τ hu' ⟨hτI.1.trans ht'.1, ht'.2⟩ hσI hτI e.symm hστ.symm (by linarith [hu.2])
            linarith [ht'.1]
          · exact (hblt u ⟨hu0, by linarith [hu.2]⟩).ne e
      · exact hsJ.1 (by rw [hΓ]; exact Or.inl ⟨s, ⟨h, hs.2⟩, rfl⟩)
    have hJC : ∀ t ∈ Icc (0 : ℝ) 1, c t ∉ InteractingSLE.WangWu.jordanIn Γ := by
      intro t ht htJ
      rcases lt_or_ge t τ with h | h
      · refine hcon (E c '' Icc (-1) t) (isPreconnected_Icc.image _ hEc.cont.continuousOn) ?_ (c t)
          ⟨t, ⟨by linarith [ht.1], le_rfl⟩, eE c t ht⟩ (E c (-1)) ⟨-1, ⟨le_rfl, by linarith [ht.1]⟩, rfl⟩
          (by rw [hEm c hc0 (-1) (by norm_num)]; exact fun h' => by linarith [h'.1]) htJ
        refine Set.disjoint_left.2 ?_
        rintro z ⟨u, hu, rfl⟩ hzΓ
        rcases lt_or_ge u 0 with hu0 | hu0
        · have := (hΓs _ hzΓ).1
          rw [hEm c hc0 u hu0] at this; linarith
        · have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu0, hu.2.trans ht.2⟩
          rw [eE c u hu'] at hzΓ
          rcases hΓm _ hzΓ with ⟨s', hs', e⟩ | ⟨t', ht', e⟩ | e
          · have hs'I : s' ∈ Icc (0 : ℝ) 1 := ⟨hσI.1.trans hs'.1, hs'.2⟩
            have h2 : s' = σ := le_antisymm (hmax s' hs'I u hu' e) hs'.1
            rw [h2, ← hστ] at e
            have := hcI hτI hu' e
            linarith [hu.2]
          · have := hcI ⟨hτI.1.trans ht'.1, ht'.2⟩ hu' e
            linarith [ht'.1, hu.2]
          · exact (hclt u ⟨hu0, by linarith [hu.2]⟩).ne e
      · exact htJ.1 (by rw [hΓ]; exact Or.inr (Or.inl ⟨t, ⟨h, ht.2⟩, rfl⟩))
    have hJsub : InteractingSLE.WangWu.jordanIn Γ ⊆ I.openStrip \ (b '' Icc 0 1 ∪ c '' Icc 0 1) := by
      intro x hx
      refine ⟨hJs hx, ?_⟩
      rintro (⟨s, hs, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact hJB s hs hx
      · exact hJC t ht hx
    -- The point of the edge, and a small disc about it off both lines.
    obtain ⟨p, hp⟩ : ∃ p : ℂ, p = (I.modulus : ℂ) + y' * Complex.I := ⟨_, rfl⟩
    have hpre : p.re = I.modulus := by rw [hp]; simp
    have hpim : p.im = y' := by rw [hp]; simp
    have hpΓ : p ∈ Γ := by
      have hd : 0 < (c 1).im - (b 1).im := by linarith
      obtain ⟨α, hα⟩ : ∃ α : ℝ, α = (y' - (b 1).im) / ((c 1).im - (b 1).im) := ⟨_, rfl⟩
      have hα0 : 0 ≤ α := by rw [hα]; exact div_nonneg (by linarith) hd.le
      have hα1 : α ≤ 1 := by rw [hα, div_le_one hd]; linarith
      have hαe : α * ((c 1).im - (b 1).im) = y' - (b 1).im := by rw [hα]; exact div_mul_cancel₀ _ hd.ne'
      rw [hΓ]
      refine Or.inr (Or.inr ⟨α, 1 - α, hα0, by linarith, by ring, ?_⟩)
      apply Complex.ext
      · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, hc1, hb1, hpre]; ring
      · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, hpim]; linear_combination hαe
    have hpnot : ∀ d : ℝ → ℂ, (d 0).re = 0 → (∀ t ∈ Ico (0 : ℝ) 1, (d t).re < I.modulus) → (d 1).im ≠ y' →
        p ∉ range (E d) := by
      rintro d h0 hlt hne ⟨u, hu⟩
      rcases lt_or_ge u 0 with h | h
      · have := congrArg Complex.re hu
        rw [hEm d h0 u h, hpre] at this; linarith
      rcases lt_or_ge u 1 with h' | h'
      · have := congrArg Complex.re hu
        rw [eE d u ⟨h, h'.le⟩, hpre] at this
        exact (hlt u ⟨h, h'⟩).ne this
      · have := congrArg Complex.im hu
        rw [hE, if_neg (not_lt.2 h)] at this
        split_ifs at this with h2
        · rw [show u = 1 by linarith] at this; exact hne (this.trans hpim)
        · rw [Complex.add_im, Complex.ofReal_im, add_zero] at this; exact hne (this.trans hpim)
    have hclr : ∀ d : ℝ → ℂ, IGBlueprint.Lib.N29_1.ProperLine (E d) → IsClosed (range (E d)) := by
      intro d hd
      obtain ⟨hU, hD, -, hcov, -⟩ := hd.sides
      rw [← isOpen_compl_iff, ← hcov]; exact hU.union hD
    obtain ⟨r1, hr1, hb'⟩ := Metric.isOpen_iff.1 (hclr b hEb).isOpen_compl p (hpnot b hb0 hblt hy1.ne)
    obtain ⟨r2, hr2, hc'⟩ := Metric.isOpen_iff.1 (hclr c hEc).isOpen_compl p (hpnot c hc0 hclt hy2.ne')
    obtain ⟨r, hr0, hrb, hrc, hrm⟩ : ∃ r : ℝ, 0 < r ∧ Metric.ball p r ⊆ (range (E b))ᶜ ∧
        Metric.ball p r ⊆ (range (E c))ᶜ ∧ r ≤ I.modulus :=
      ⟨min (min r1 r2) I.modulus, lt_min (lt_min hr1 hr2) hm,
        (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))).trans hb',
        (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))).trans hc', min_le_right _ _⟩
    obtain ⟨ρ, hρ0, hρr⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < r := ⟨r / 2, by positivity, by linarith⟩
    -- The left half of the disc lies inside the curve.
    have hLJ : Metric.ball p r ∩ {z : ℂ | z.re < I.modulus} ⊆ InteractingSLE.WangWu.jordanIn Γ := by
      obtain ⟨z, hzb, hzJ⟩ := mem_closure_iff.1 (InteractingSLE.WangWu.mem_closure_jordanIn hJ hpΓ)
        (Metric.ball p r) Metric.isOpen_ball (Metric.mem_ball_self hr0)
      refine InteractingSLE.WangWu.IsPreconnected.subset_jordanIn hJ
        ((convex_ball p r).inter (convex_halfSpace_re_lt I.modulus)).isPreconnected
        (Set.disjoint_left.2 fun w hw hwΓ => ?_) ⟨z, ⟨hzb, (show z.re ∈ Ioo 0 I.modulus from hJs hzJ).2⟩, hzJ⟩
      rcases hΓm w hwΓ with ⟨s, hs, rfl⟩ | ⟨t, ht, rfl⟩ | e
      · exact hrb hw.1 ⟨s, eE b s ⟨hσI.1.trans hs.1, hs.2⟩⟩
      · exact hrc hw.1 ⟨t, eE c t ⟨hτI.1.trans ht.1, ht.2⟩⟩
      · exact (show w.re < I.modulus from hw.2).ne e
    have hz0b : p - (ρ : ℂ) ∈ Metric.ball p r := by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hρ0]; exact hρr
    have hqb : p + (ρ : ℂ) ∈ Metric.ball p r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hρ0]; exact hρr
    have hz0J : p - (ρ : ℂ) ∈ InteractingSLE.WangWu.jordanIn Γ := hLJ ⟨hz0b, by
      show (p - (ρ : ℂ)).re < I.modulus
      rw [Complex.sub_re, Complex.ofReal_re, hpre]; linarith⟩
    have hz0S := hJsub hz0J
    -- The chamber is the inside of the curve.
    obtain ⟨K, hK⟩ : ∃ K : Set ℂ,
        K = connectedComponentIn (I.openStrip \ (b '' Icc 0 1 ∪ c '' Icc 0 1)) (p - (ρ : ℂ)) := ⟨_, rfl⟩
    have hKsub : K ⊆ I.openStrip \ (b '' Icc 0 1 ∪ c '' Icc 0 1) := by
      rw [hK]; exact connectedComponentIn_subset _ _
    have hz0K : p - (ρ : ℂ) ∈ K := by rw [hK]; exact mem_connectedComponentIn hz0S
    have hKP : IsPreconnected K := by rw [hK]; exact isPreconnected_connectedComponentIn
    have hJK : InteractingSLE.WangWu.jordanIn Γ ⊆ K := by
      rw [hK]; exact (InteractingSLE.WangWu.isPreconnected_jordanIn hJ).subset_connectedComponentIn hz0J hJsub
    have hKJ : K ⊆ InteractingSLE.WangWu.jordanIn Γ := by
      refine hKP.subset_left_of_subset_union (InteractingSLE.WangWu.isOpen_jordanIn hJ)
        isClosed_closure.isOpen_compl (disjoint_compl_right_iff_subset.2 subset_closure) (fun w hw => ?_)
        ⟨_, hz0K, hz0J⟩
      by_cases hc : w ∈ closure (InteractingSLE.WangWu.jordanIn Γ)
      · rw [InteractingSLE.WangWu.closure_jordanIn hJ] at hc
        rcases hc with hc | hc
        · exact Or.inl hc
        · exfalso
          have hwS := hKsub hw
          rcases hΓm w hc with ⟨s, hs, rfl⟩ | ⟨t, ht, rfl⟩ | e
          · exact hwS.2 (Or.inl ⟨s, ⟨hσI.1.trans hs.1, hs.2⟩, rfl⟩)
          · exact hwS.2 (Or.inr ⟨t, ⟨hτI.1.trans ht.1, ht.2⟩, rfl⟩)
          · exact (show w.re ∈ Ioo 0 I.modulus from hwS.1).2.ne e
      · exact Or.inr hc
    -- Sides of the chamber.
    have hstr : ∀ d : ℝ → ℂ, (d 0).re = 0 → (d 1).re = I.modulus → ∀ w ∈ I.openStrip, w ∈ range (E d) →
        w ∈ d '' Icc 0 1 := by
      rintro d h0 h1 w hw ⟨u, rfl⟩
      have hw' : (E d u).re ∈ Ioo 0 I.modulus := hw
      rcases lt_or_ge u 0 with h | h
      · rw [hEm d h0 u h] at hw'; linarith [hw'.1]
      rcases le_or_gt u 1 with h' | h'
      · exact ⟨u, ⟨h, h'⟩, (eE d u ⟨h, h'⟩).symm⟩
      · exfalso
        rw [hE, if_neg (not_lt.2 h), if_neg (not_le.2 h'), Complex.add_re, Complex.ofReal_re, h1] at hw'
        linarith [hw'.2]
    have hKb : Disjoint K (range (E b)) := Set.disjoint_left.2 fun w hw hr =>
      (hKsub hw).2 (Or.inl (hstr b hb0 hb1 w (hKsub hw).1 hr))
    have hKc : Disjoint K (range (E c)) := Set.disjoint_left.2 fun w hw hr =>
      (hKsub hw).2 (Or.inr (hstr c hc0 hc1 w (hKsub hw).1 hr))
    have hfar : ∀ d : ℝ → ℂ, (d 0).re = 0 → (∀ t ∈ Icc (0 : ℝ) 1, (d t).re ∈ Icc 0 I.modulus) →
        ∀ w : ℂ, I.modulus < w.re → w ∈ range (E d) → w.im = (d 1).im := by
      rintro d h0 hd w hw ⟨u, rfl⟩
      rcases lt_or_ge u 0 with h | h
      · rw [hEm d h0 u h] at hw; linarith
      rcases le_or_gt u 1 with h' | h'
      · rw [eE d u ⟨h, h'⟩] at hw; linarith [(hd u ⟨h, h'⟩).2]
      · rw [hE, if_neg (not_lt.2 h), if_neg (not_le.2 h'), Complex.add_im, Complex.ofReal_im, add_zero]
    have hqup : p + (ρ : ℂ) ∈ IGBlueprint.Lib.N29_1.upSet (E b) := hEb.mem_upSet_of_ray fun t ht hr => by
      have h1 := hfar b hb0 hbre _ (by
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, hpre]; linarith) hr
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
        Complex.I_im, mul_zero, mul_one, zero_mul, add_zero, zero_add, hpim] at h1
      linarith
    have hqdn : p + (ρ : ℂ) ∈ IGBlueprint.Lib.N29_1.downSet (E c) := hEc.mem_downSet_of_ray fun t ht hr => by
      have h1 := hfar c hc0 hcre _ (by
        simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, hpre]; linarith) hr
      simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, add_zero, zero_add, hpim] at h1
      linarith
    have hballP : IsPreconnected (Metric.ball p r) := (convex_ball p r).isPreconnected
    have hz0up : p - (ρ : ℂ) ∈ IGBlueprint.Lib.N29_1.upSet (E b) :=
      (hside _ hEb _ hballP (Set.disjoint_left.2 fun x hx => hrb hx) _ hqb).1 hqup hz0b
    have hz0dn : p - (ρ : ℂ) ∈ IGBlueprint.Lib.N29_1.downSet (E c) :=
      (hside _ hEc _ hballP (Set.disjoint_left.2 fun x hx => hrc hx) _ hqb).2 hqdn hz0b
    refine ⟨K, σ, hσI, ⟨τ, hτI, hστ⟩, ⟨p - (ρ : ℂ), hz0S, hK⟩, ?_,
      fun w hw => ⟨(hside _ hEb K hKP hKb _ hz0K).1 hz0up hw, (hside _ hEc K hKP hKc _ hz0K).2 hz0dn hw⟩, ?_⟩
    · rw [← hp]
      filter_upwards [inter_mem_nhdsWithin I.openStrip (Metric.ball_mem_nhds p hr0)] with w hw
      exact hJK (hLJ ⟨hw.2, (show w.re ∈ Ioo 0 I.modulus from hw.1).2⟩)
    · have hz0Γ : p - (ρ : ℂ) ∈ Γᶜ := hz0J.1
      have hbd : Bornology.IsBounded (connectedComponentIn Γᶜ (p - (ρ : ℂ))) := hz0J.2
      have hcc : connectedComponentIn Γᶜ (p - (ρ : ℂ)) = K := by
        rw [InteractingSLE.WangWu.connectedComponentIn_eq_jordanIn hJ hz0Γ hbd]
        exact (Subset.antisymm hKJ hJK).symm
      have hbσΓ : b σ ∈ Γ := by rw [hΓ]; exact Or.inl ⟨σ, ⟨le_rfl, hσI.2⟩, rfl⟩
      have hb1Γ : b 1 ∈ Γ := by rw [hΓ]; exact Or.inl ⟨1, ⟨hσI.2, le_rfl⟩, rfl⟩
      obtain ⟨f, hf, -⟩ := IGBlueprint.Lib.N4_5.exists_stripChart hJ hz0Γ hbd hbσΓ hb1Γ
        fun e => hσ1.ne (hbI hσI ⟨zero_le_one, le_rfl⟩ e)
      rw [hcc] at hf
      exact ⟨f, hf⟩
  obtain ⟨b, c, hbC, hbI, hcC, hcI, hbre, hcre, hblt, hclt, hb0, hbc0, hb1, hc1, ⟨k, hbk⟩, hBtr, hCtr,
    hgap, hbelow⟩ := key
  -- A translate of the point of the edge lies strictly between the ends of the two pieces.
  obtain ⟨n, hn1, hn2⟩ : ∃ n : ℤ, (b 1).im < y - fullTurn * n ∧ y - fullTurn * n < (c 1).im := by
    have hT : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
    have hTne : fullTurn ≠ 0 := hT.ne'
    have hb1im : (b 1).im = (value A.finish).im + fullTurn * k := by rw [hbk]; simp [deck] <;> ring
    have hc1im : (c 1).im = (b 1).im + fullTurn := by rw [hc1]; simp <;> ring
    have ht : fullTurn * ((y - (b 1).im) / fullTurn) = y - (b 1).im := by field_simp
    have h1 := Int.floor_le ((y - (b 1).im) / fullTurn)
    have h2 := Int.lt_floor_add_one ((y - (b 1).im) / fullTurn)
    have h1' := mul_le_mul_of_nonneg_left h1 hT.le
    have h2' := mul_lt_mul_of_pos_left h2 hT
    refine ⟨⌊(y - (b 1).im) / fullTurn⌋, lt_of_le_of_ne (by linarith) fun h => ?_, ?_⟩
    · apply hy0 (⌊(y - (b 1).im) / fullTurn⌋ + k)
      push_cast; rw [mul_add]; linarith
    · rw [hc1im]; rw [mul_add, mul_one] at h2'; linarith
  have hc1re : (c 1).re = I.modulus := by rw [hc1]; simp [hb1]
  obtain ⟨K, σ, hσ, hσc, ⟨z, hz, hK⟩, hev, hKs, f, hf⟩ :=
    core b c _ hbC hbI hcC hcI hbre hcre hblt hclt hb0 hbc0 hb1 hc1re hn1 hn2 hbelow
  have hD : (⟨pt '' K, pt (b σ), pt (b 1)⟩ : Chamber) ∈ I.disks A (!j) := by
    have hS : I.strip \ ((I.pieces A (!j)).1.trace ∪ (I.pieces A (!j)).2.trace) =
        pt '' (I.openStrip \ (b '' Icc 0 1 ∪ c '' Icc 0 1)) := by
      rw [hBtr, hCtr, image_sdiff pinj, image_union]; rfl
    have h1 : IsComp (I.strip \ ((I.pieces A (!j)).1.trace ∪ (I.pieces A (!j)).2.trace)) (pt '' K) := by
      refine ⟨pt z, ?_, ?_⟩
      · rw [hS]; exact mem_image_of_mem _ hz
      · rw [hS, hK, hptcc _ _ hz]
    have h3 : pt '' K ⊆ pt '' I.gap A (!j) := image_mono (hKs.trans hgap)
    have h4 : pt (b σ) ∈ (I.pieces A (!j)).1.trace ∩ (I.pieces A (!j)).2.trace := by
      obtain ⟨τ, hτ, hτe⟩ := hσc
      rw [hBtr, hCtr]
      exact ⟨⟨b σ, ⟨σ, hσ, rfl⟩, rfl⟩, ⟨b σ, ⟨τ, hτ, hτe⟩, rfl⟩⟩
    have h5 : pt (b 1) ∈ I.oneEdge := ⟨b 1, hb1, rfl⟩
    exact ⟨h1, ⟨f, hf⟩, h3, h4, Or.inl h5⟩
  refine ⟨n, _, hD, ?_, ?_⟩
  · -- The translated point of the edge is a limit of points of the chamber.
    have hpcl : (I.modulus : ℂ) + (y - fullTurn * n : ℝ) * Complex.I ∈ closure I.openStrip := by
      refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ))
        (f := fun t : ℝ => (I.modulus : ℂ) + (y - fullTurn * n : ℝ) * Complex.I - (t : ℂ)) ?_ ?_
      · have : Tendsto (fun t : ℝ => (I.modulus : ℂ) + (y - fullTurn * n : ℝ) * Complex.I - (t : ℂ)) (𝓝 0)
            (𝓝 ((I.modulus : ℂ) + (y - fullTurn * n : ℝ) * Complex.I - ((0 : ℝ) : ℂ))) :=
          (continuous_const.sub Complex.continuous_ofReal).tendsto 0
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT hm] with t ht
        show (_ : ℂ).re ∈ Ioo 0 I.modulus
        simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]
        constructor <;> linarith [ht.1, ht.2]
    have : (𝓝[I.openStrip] ((I.modulus : ℂ) + (y - fullTurn * n : ℝ) * Complex.I)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 hpcl
    refine ⟨pt ((I.modulus : ℂ) + (y - fullTurn * n : ℝ) * Complex.I), ?_, _, ?_, rfl⟩
    · exact mem_closure_of_tendsto ((pcont.tendsto _).mono_left nhdsWithin_le_nhds)
        (hev.mono fun w hw => mem_image_of_mem pt hw)
    · show (_ : ℂ).re = I.modulus
      simp
  · -- The chart of the chamber is onto, so it has a right inverse near the point.
    have hsc : StripChart (Chamber.chart ⟨pt '' K, pt (b σ), pt (b 1)⟩) (pt '' K) (pt (b σ)) (pt (b 1)) :=
      Classical.epsilon_spec (p := fun f => StripChart f (pt '' K) (pt (b σ)) (pt (b 1))) ⟨f, hf⟩
    have hbij := hsc.1.1.1.2.2.1
    refine ⟨fun w => if h : ∃ ζ ∈ QuantumZipper.H,
      Chamber.chart ⟨pt '' K, pt (b σ), pt (b 1)⟩ (pt ζ) = pt w then h.choose else 0, ?_⟩
    filter_upwards [hev] with w hw
    have hex : ∃ ζ ∈ QuantumZipper.H, Chamber.chart ⟨pt '' K, pt (b σ), pt (b 1)⟩ (pt ζ) = pt w := by
      obtain ⟨q, hq, hfq⟩ := hbij.2.2 (mem_image_of_mem pt hw)
      obtain ⟨ζ, hζ, rfl⟩ := hq
      exact ⟨ζ, hζ, hfq⟩
    simp only [dif_pos hex]
    exact hex.choose_spec

end IGBlueprint.E3
