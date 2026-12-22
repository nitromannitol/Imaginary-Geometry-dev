import IGBlueprint.Lib.N27_1Pieces

/-! Node 27.1, piece 13g: the trial predicate with the height along the incoming ray made strictly
positive and the flattening and the two turn integers written out. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6

namespace Items
namespace Versions
variable {Ω : Type} [MeasurableSpace Ω] {d : Exp Ω} {k : ℝ} {j n : ℕ}

/-- The one-sided height is strictly positive just before the meeting time when the incoming ray
stays off the earlier part of the receiver. -/
theorem height_pos_of_fromSide {a b : Passage} {f : Flattening} {e : Side} {s t T : ℝ}
    (ha : a.localArc s) (hb : b.localArc t) (hst : a.pos s = b.pos t) (hsT : s < T)
    (hf : f.straight a s) (hside : f.fromSide e b t)
    (hout : ∀ᶠ u in 𝓝[<] t, b.pos u ∉ a.earlier T) :
    ∀ᶠ u in 𝓝[<] t, 0 < f.height e b u := by
  obtain ⟨da, hda, haI, hac, -, -⟩ := ha
  obtain ⟨db, hdb, -, hbc, -, -⟩ := hb
  obtain ⟨-, h0, N, hN, hmono, him⟩ := hf
  obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1 hN
  set δ := min (min da (r / 2)) ((T - s) / 2) with hδdef
  have hδ : 0 < δ := lt_min (lt_min hda (half_pos hr)) (half_pos (sub_pos.2 hsT))
  have hδa : δ ≤ da := (min_le_left _ _).trans (min_le_left _ _)
  have hδr : δ ≤ r / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδT : δ ≤ (T - s) / 2 := min_le_right _ _
  have hsub : Icc (s - δ) (s + δ) ⊆ Icc (s - da) (s + da) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hsubN : Icc (s - δ) (s + δ) ⊆ N := by
    intro v hv
    refine hrN ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
  set g : ℝ → ℝ := fun v => (f.F (a.pos v)).re with hg
  have hgc : ContinuousOn g (Icc (s - δ) (s + δ)) :=
    Complex.continuous_re.comp_continuousOn (f.F.continuous.comp_continuousOn (hac.mono hsub))
  have hgs : g s = 0 := by simp [hg, h0]
  have hsI : s ∈ Icc (s - δ) (s + δ) := ⟨by linarith, by linarith⟩
  have hlo : g (s - δ) < 0 := by
    have h := hmono (hsubN (left_mem_Icc.2 (by linarith))) (hsubN hsI) (by linarith : s - δ < s)
    rwa [hgs] at h
  have hhi : 0 < g (s + δ) := by
    have h := hmono (hsubN hsI) (hsubN (right_mem_Icc.2 (by linarith))) (by linarith : s < s + δ)
    rwa [hgs] at h
  have hbt : ContinuousAt b.pos t :=
    hbc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have htend : Tendsto (fun u => (f.F (b.pos u)).re) (𝓝[<] t) (𝓝 0) := by
    have h : ContinuousAt (fun u => (f.F (b.pos u)).re) t :=
      Complex.continuous_re.continuousAt.comp (f.F.continuous.continuousAt.comp hbt)
    have e0 : (f.F (b.pos t)).re = 0 := by rw [← hst, h0, Complex.zero_re]
    have h' := h.tendsto
    rw [e0] at h'
    exact h'.mono_left nhdsWithin_le_nhds
  filter_upwards [hside.1, hout, htend (Ioo_mem_nhds hlo hhi)] with u hu huo huI
  refine lt_of_le_of_ne hu fun hz => huo ?_
  have hsign : e.sign ≠ 0 := by
    cases e <;> norm_num [Side.sign]
  have hz' : (f.F (b.pos u)).im = 0 := by
    have h : -e.sign * (f.F (b.pos u)).im = 0 := hz.symm
    exact (mul_eq_zero.1 h).resolve_left (neg_ne_zero.2 hsign)
  obtain ⟨v, hv, hvu⟩ := intermediate_value_Icc (by linarith : s - δ ≤ s + δ) hgc
    ⟨huI.1.le, huI.2.le⟩
  have heq : a.pos v = b.pos u := by
    refine f.F.injective (Complex.ext hvu ?_)
    rw [him v (hsubN hv), hz']
  refine subset_closure ⟨v, ⟨haI (hsub hv), ?_⟩, heq⟩
  show v ≤ T
  linarith [hv.2]

-- 13g
theorem strictTest {u : Joint} (ho : ok d n u) (hc : centered d u) :
    d.realTrial k j u.1 n u.2.1 u.2.2 ↔
      ∃ (s t : ℝ) (f : Flattening) (m l : ℤ), test d k j n u s t f m l := by
  unfold Exp.realTrial Passage.trial test
  dsimp only
  constructor
  · rintro ⟨s, t, hfirst, hV, ⟨hp, f, hstr, hside, m, l, hbr, h0⟩, hout⟩
    have hpos := height_pos_of_fromSide hp.1 hp.2.1 hp.2.2 hfirst.2.1 hstr hside hout
    exact ⟨s, t, f, m, l, hfirst, hV, hstr, hpos, hbr, h0, hout⟩
  · rintro ⟨s, t, f, m, l, hfirst, hV, hstr, hpos, hbr, h0, hout⟩
    refine ⟨s, t, hfirst, hV, ⟨⟨hfirst.2.2.1.1, hfirst.2.2.2.1.1, hfirst.2.2.2.2.1⟩, f, hstr,
      ⟨hpos.mono fun _ h => h.le, hpos.frequently⟩, m, l, hbr, h0⟩, hout⟩

end Versions
end Items
end IGBlueprint.Lib.N27_1.Q025
