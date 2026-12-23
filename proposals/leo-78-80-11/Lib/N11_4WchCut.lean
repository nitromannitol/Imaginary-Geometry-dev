import IGBlueprint.Lib.N11_4WchCap
import IGBlueprint.Lib.N14_1FinTrcFwdRdg
import IGBlueprint.Lib.N14_1FinTrcCorFn
import IGBlueprint.Lib.S2_N11_4GateMarkov
import IGBlueprint.Lib.N8_2Wall

/-!
# Node 11.4, `WallChange`: two chords which agree near the start

`Near d d' φ ℓ`: the region of `d` lies in the region of `d'`, `φ` is the change of charts, and on the interval `(-ℓ, ℓ)` of the boundary next
to the start the two chords have the same banks, without marks and without weights. `cut_near`: the arc `emb T a b [-1, 1]` cuts off a part of
the region of `d` on which the gate lemma applies to the two chords, with a function `u` which vanishes on any given closed set off the arc.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ENNReal

namespace IGBlueprint.Lib.N11_4Wch
open IGBlueprint
open IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint.Lib.N13_1Fin (Sem)
open IGBlueprint.Lib.N9_3Fin (Cht ext)
open QuantumZipper (H)

attribute [-instance] curveTopology

/-- The boundary interval next to the start. -/
def seg (ℓ : ℝ) : Set Sph := realPt '' Ioo (-ℓ) ℓ

/-- Two chords which agree near the start; the region of the first lies in the region of the second. -/
structure Near (d d' : ChordData) (φ : SphereMap) (ℓ : ℝ) : Prop where
  good : d.good
  legal : d.w.legal
  good' : d'.good
  legal' : d'.w.legal
  pos : 0 < ℓ
  cont : ContinuousOn φ (half ∪ seg ℓ)
  eq : ∀ p ∈ half ∪ seg ℓ, d'.f (φ p) = d.f p
  up : MapsTo φ half half
  diff : DifferentiableOn ℂ (localCoord φ) H
  inj : InjOn φ (half ∪ seg ℓ)
  zero : φ (pt 0) = pt 0
  flat : ∀ s : Side, ∀ x ∈ s.ray, x ∈ Ioo (-ℓ) ℓ → x ∉ d.w.marks ∧ d.w.cum s |x| = 0 ∧
    ∃ y ∈ s.ray, φ (realPt x) = realPt y ∧ y ∉ d'.w.marks ∧ d'.w.cum s |y| = 0
  tip : ∀ q ∈ closure half, d.f q = d.f (pt 0) → q = pt 0
  fin : ∀ x ∈ Ioo (-ℓ) ℓ, d.f (realPt x) ≠ pole
  top : d.f pole ∉ d.region

theorem zero_real : pt 0 = realPt 0 := by show pt 0 = pt ((0 : ℝ) : ℂ); rw [Complex.ofReal_zero]

theorem real_inj {x y : ℝ} (h : realPt x = realPt y) : x = y := Complex.ofReal_injective (OnePoint.coe_injective h)

theorem ray_ex {x : ℝ} (hx : x ≠ 0) : ∃ s : Side, x ∈ s.ray := by
  rcases lt_or_gt_of_ne hx with h | h
  · exact ⟨.left, show 0 < (-1 : ℝ) * x by linarith⟩
  · exact ⟨.right, show 0 < (1 : ℝ) * x by linarith⟩

theorem list_bound (l : List (ℝ × ℝ)) (r : ℝ) :
    |(l.map fun p => if |p.1| ≤ r then p.2 else 0).sum| ≤ (l.map fun p => |p.2|).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    split_ifs
    · exact le_rfl
    · simp

/-- Two words have a common bound. -/
theorem bound_two (d d' : ChordData) : ∃ (N : ℕ) (B : ℝ), 0 < B ∧ d.bounded N B ∧ d'.bounded N B := by
  set S : ChordData → Side → ℝ := fun e s => ((e.w.atSide s).map fun p => |p.2|).sum with hS
  have h0 : ∀ e s, 0 ≤ S e s := fun e s => List.sum_nonneg fun x hx => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx; exact abs_nonneg _
  have h1 : ∀ (e : ChordData) s r, |e.w.cum s r| ≤ S e s := fun e s r => by
    rw [show e.w.cum s r = ((e.w.atSide s).map fun p => if |p.1| ≤ r then p.2 else 0).sum from
      N8_2Wall.sum_get (e.w.atSide s) fun p => if |p.1| ≤ r then p.2 else 0]
    exact list_bound _ _
  refine ⟨(d.w.atSide .left).length + (d.w.atSide .right).length + (d'.w.atSide .left).length + (d'.w.atSide .right).length,
    S d .left + S d .right + S d' .left + S d' .right + 1, ?_, fun s => ⟨?_, fun r _ => ?_⟩, fun s => ⟨?_, fun r _ => ?_⟩⟩
  · linarith [h0 d .left, h0 d .right, h0 d' .left, h0 d' .right]
  · cases s <;> omega
  · have := h1 d s r
    cases s <;> linarith [h0 d .left, h0 d .right, h0 d' .left, h0 d' .right]
  · cases s <;> omega
  · have := h1 d' s r
    cases s <;> linarith [h0 d .left, h0 d .right, h0 d' .left, h0 d' .right]

/-- The far part of the real line is joined to `∞`. -/
theorem far_conn' (β : ℝ) : IsPreconnected (insert pole (realPt '' Ici β)) := by
  have hc : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
  refine (isPreconnected_Ici.image _ hc.continuousOn).subset_closure (subset_insert _ _) (insert_subset ?_ subset_closure)
  have h1 : Tendsto realPt atTop (𝓝 pole) := by
    refine Tendsto.comp (g := pt) (y := cocompact ℂ) ?_ ?_
    · have := OnePoint.tendsto_coe_infty (X := ℂ)
      rwa [coclosedCompact_eq_cocompact] at this
    · exact (Complex.isometry_ofReal.isClosedEmbedding.tendsto_cocompact).mono_left atTop_le_cocompact
  exact mem_closure_of_tendsto h1 (by filter_upwards [eventually_ge_atTop β] with x hx using ⟨x, hx, rfl⟩)

namespace Near
variable {d d' : ChordData} {φ : SphereMap} {ℓ T a b : ℝ}

theorem inj_half (n : Near d d' φ ℓ) : InjOn d.f half := n.good.2.1.1.2.2.1.injOn

theorem real_off (n : Near d d' φ ℓ) (x : ℝ) : d.f (realPt x) ∉ d.region :=
  N11_4Gate.boundary_off n.good (real_closed x) (real_not x) (OnePoint.coe_ne_infty _)

/-- Where the embedding goes. -/
theorem emb_mem (hT : 0 < T) (ha : a ∈ Ioo (-ℓ) 0) (hb : b ∈ Ioo 0 ℓ) : MapsTo (emb T a b) (closure half) (half ∪ seg ℓ) := by
  intro p hp
  rcases half_cases hp with h | rfl | ⟨x, rfl⟩
  · exact .inl ((emb_cht hT ha.2 hb.1).up h)
  · rw [emb_pole, zero_real]; exact .inr ⟨0, ⟨by linarith [hb.1, hb.2], by linarith [hb.1, hb.2]⟩, rfl⟩
  · by_cases hx : |x| < 1
    · exact .inl (emb_cut hT ha.2 hb.1 hx)
    · rcases le_abs'.1 (not_lt.1 hx) with h | h
      · obtain ⟨-, p, hp, e⟩ := emb_real hT ha.2 hb.1 (x := -x) (by linarith)
        rw [neg_neg] at e
        exact .inr ⟨p, ⟨by linarith [hp.1, hb.1, hb.2], hp.2.trans_lt hb.2⟩, e.symm⟩
      · obtain ⟨⟨p, hp, e⟩, -⟩ := emb_real hT ha.2 hb.1 h
        exact .inr ⟨p, ⟨ha.1.trans_le hp.1, by linarith [hp.2, hb.1, hb.2]⟩, e.symm⟩

/-- The banks of the embedding. -/
theorem emb_bank (hT : 0 < T) (ha : a ∈ Ioo (-ℓ) 0) (hb : b ∈ Ioo 0 ℓ) {x : ℝ} (hx : 1 ≤ |x|) :
    ∃ p ∈ Ioo (-ℓ) ℓ, p ≠ 0 ∧ emb T a b (realPt x) = realPt p := by
  rcases le_abs'.1 hx with h | h
  · obtain ⟨-, p, hp, e⟩ := emb_real hT ha.2 hb.1 (x := -x) (by linarith)
    rw [neg_neg] at e
    exact ⟨p, ⟨by linarith [hp.1, hb.1, hb.2], hp.2.trans_lt hb.2⟩, hp.1.ne', e⟩
  · obtain ⟨⟨p, hp, e⟩, -⟩ := emb_real hT ha.2 hb.1 h
    exact ⟨p, ⟨ha.1.trans_le hp.1, by linarith [hp.2, hb.1, hb.2]⟩, hp.2.ne, e⟩

theorem beyond (n : Near d d' φ ℓ) (hT : 0 < T) (ha : a ∈ Ioo (-ℓ) 0) (hb : b ∈ Ioo 0 ℓ) :
    N14_1FinTrcFwd.Beyond d (d.f ∘ emb T a b) (emb T a b) where
  good := n.good
  legal := n.legal
  sem := have h := emb_cht hT ha.2 hb.1; ⟨h.cont, h.inj.mono subset_closure, h.up, h.diff⟩
  inj := (emb_cht hT ha.2 hb.1).inj
  eq _ _ := rfl
  top := emb_pole
  cut _ hx := emb_cut hT ha.2 hb.1 hx
  bank x hx := by obtain ⟨p, -, -, e⟩ := emb_bank hT ha hb hx; rw [e]; exact real_not p

theorem beyond' (n : Near d d' φ ℓ) (hT : 0 < T) (ha : a ∈ Ioo (-ℓ) 0) (hb : b ∈ Ioo 0 ℓ) :
    N14_1FinTrcFwd.Beyond d' (d.f ∘ emb T a b) (φ ∘ emb T a b) where
  good := n.good'
  legal := n.legal'
  sem := by
    have h := emb_cht hT ha.2 hb.1
    have hm := emb_mem hT ha hb
    refine ⟨n.cont.comp h.cont hm, (n.inj.comp h.inj hm).mono subset_closure, n.up.comp h.up, ?_⟩
    refine (n.diff.comp h.diff h.mapsH).congr fun z hz => ?_
    show value (φ (emb T a b (pt z))) = value (φ (pt (localCoord (emb T a b) z)))
    obtain ⟨w, -, hw⟩ := h.up ⟨z, hz, rfl⟩
    show _ = value (φ (pt (value (emb T a b (pt z)))))
    rw [← hw]; rfl
  inj := n.inj.comp (emb_cht hT ha.2 hb.1).inj (emb_mem hT ha hb)
  eq p hp := n.eq _ (emb_mem hT ha hb hp)
  top := by show φ (emb T a b pole) = _; rw [emb_pole, n.zero]
  cut _ hx := n.up (emb_cut hT ha.2 hb.1 hx)
  bank x hx := by
    obtain ⟨p, hp, h0, e⟩ := emb_bank hT ha hb hx
    obtain ⟨s, hs⟩ := ray_ex h0
    obtain ⟨-, -, y, -, e', -⟩ := n.flat s p hs hp
    show φ (emb T a b (realPt x)) ∉ half
    rw [e, e']; exact real_not y

end Near

end IGBlueprint.Lib.N11_4Wch
