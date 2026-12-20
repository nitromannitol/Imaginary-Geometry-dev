import IGBlueprint.Lib.N30_1RecordedBlocks
import IGBlueprint.Lib.N30_1DiskExceptions

/-! Taking a subpart of a simple recorded part gives another actual
part of the original directed curve. The original curve may revisit
points elsewhere. -/

set_option autoImplicit false
noncomputable section

open Set Topology
open scoped unitInterval

namespace IGBlueprint.Lib.N30_1Subparts

open IGBlueprint IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N4_3Rep
open IGBlueprint.Lib.N4_5B

/-- Every part on an interval inside the normalized time domain has
trace contained in the original trace, even for a nonsimple record. -/
theorem trace_part_subset {c : Curve} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (c.part a b).trace ⊆ c.trace := by
  rw [part_eq,N15_3G1Cut.trace_ofRaw]
  rintro _ ⟨t,rfl⟩
  refine ⟨a+(b-a)*(t : ℝ),?_,rfl⟩
  exact affine_mem ⟨ha,hab.trans hb⟩ ⟨ha.trans hab,hb⟩ hab t.2

/-- A nondegenerate part of a simple recorded part has a corresponding
nondegenerate interval in the original record's time. -/
theorem part_of_simple_part {c : Curve} {a b s t : ℝ} (hab : a < b)
    (hd : (c.part a b).Simple) (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) :
    ∃ u v, a ≤ u ∧ u < v ∧ v ≤ b ∧ (c.part a b).part s t = c.part u v := by
  let p := partP c a b
  have hp : c.part a b = Curve.ofRaw p := part_eq c a b
  have hL : 0 < Curve.clock p 1 := by
    rcases (clock_nonneg p 1).lt_or_eq with h | h
    · exact h
    · have he : (c.part a b).start = (c.part a b).finish := by
        rw [hp,start_ofRaw,finish_ofRaw]
        exact (N6_2.const_of_clock_one h.symm 0).trans (N6_2.const_of_clock_one h.symm 1).symm
      exact (zero_ne_one (hd ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩ he)).elim
  obtain ⟨α,hα⟩ := Phi_surj p hL ⟨s,hs,hst.le.trans ht⟩
  obtain ⟨β,hβ⟩ := Phi_surj p hL ⟨t,hs.trans hst.le,ht⟩
  have hαβ : α < β := by
    by_contra! h
    have hh := Phi_mono p h
    rw [hα,hβ] at hh
    exact hst.not_ge hh
  let u := a+(b-a)*(α : ℝ)
  let v := a+(b-a)*(β : ℝ)
  refine ⟨u,v,?_,?_,?_,?_⟩
  · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 hab.le) α.2.1)
  · dsimp [u,v]
    linarith [mul_lt_mul_of_pos_left (show (α : ℝ) < (β : ℝ) from hαβ) (sub_pos.2 hab)]
  · dsimp [v]
    nlinarith [β.2.2]
  · rw [hp]
    have hα' : phr p α = s := by
      unfold phr
      rw [projIcc_of_mem zero_le_one α.2,hα]
    have hβ' : phr p β = t := by
      unfold phr
      rw [projIcc_of_mem zero_le_one β.2,hβ]
    have hpart := part_ofRaw hL α.2 β.2 hαβ.le
    rw [hα',hβ'] at hpart
    rw [hpart,part_eq]
    apply N17_2Chart.ofFun_eq
    intro q
    change c.run (u+(v-u)*(q : ℝ)) =
      p (projIcc 0 1 zero_le_one ((α : ℝ)+((β : ℝ)-(α : ℝ))*(q : ℝ)))
    rw [projIcc_of_mem zero_le_one (affine_mem α.2 β.2 hαβ.le q.2)]
    change c.run (u+(v-u)*(q : ℝ)) =
      c.run (a+(b-a)*((α : ℝ)+((β : ℝ)-(α : ℝ))*(q : ℝ)))
    congr 1
    dsimp [u,v]
    ring

/-- Every access witnessed by one simple part transfers to the original
record with exactly the same diameter and incident side. -/
theorem oneSidedAccess_of_part {c : Curve} {A O : Set ℂ} {f : ℂ → ℂ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hd : (c.part a b).Simple)
    {z : ℂ} (h : oneSidedAccess (c.part a b) A O f z) :
    oneSidedAccess c A O f z := by
  obtain ⟨G,s,t,hs,hst,ht,hc,hG0,hGbank,hGside,hGapp⟩ := h
  obtain ⟨u,v,hu,huv,hv,he⟩ := part_of_simple_part hab hd hs hst ht
  rw [he] at hc hGbank
  exact ⟨G,u,v,ha.trans hu,huv,hv.trans hb,hc,hG0,hGbank,hGside,hGapp⟩

/-- A finite collection of simple parts may replace the original
curves in the geometric argument and then be transferred back to the
original labels with no increase in the set of exceptional prime ends. -/
theorem finiteExceptions_of_parts {m n : ℕ} {c : Fin m → Curve} {V : Window} {A : Set ℂ}
    (i : Fin n → Fin m) (a b : Fin n → ℝ)
    (hpart : ∀ j, 0 ≤ a j ∧ a j < b j ∧ b j ≤ 1 ∧ ((c (i j)).part (a j) (b j)).Simple)
    (h : finiteExceptions (fun j => (c (i j)).part (a j) (b j)) V A) :
    finiteExceptions c V A := by
  obtain ⟨O,F,hO,hF,hE⟩ := h
  refine ⟨O,F,hO,hF,hE.subset ?_⟩
  rintro x ⟨hx,hfr,hbad⟩
  refine ⟨hx,hfr,?_⟩
  rintro ⟨j,hj⟩
  obtain ⟨ha,hab,hb,hs⟩ := hpart j
  exact hbad ⟨i j,oneSidedAccess_of_part ha hab hb hs hj⟩

end IGBlueprint.Lib.N30_1Subparts
