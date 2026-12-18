import IGBlueprint.Lib.N30_1ProjectionSplit
import IGBlueprint.Lib.StrongMarkovConcat
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.N6_2
import IGBlueprint.Lib.N15_3G1Cut

/-! Finite simple raw subdivisions are genuine simple parts of the frozen
curve, even when the whole record visits a point more than once. -/

set_option autoImplicit false
noncomputable section

open Set Topology Complex
open scoped Classical unitInterval

namespace IGBlueprint.Lib.N30_1RecordedBlocks

open IGBlueprint IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N4_3Rep
open IGBlueprint.Lib.N4_5B

/-- A nondegenerate raw-clock interval with injective trace is a simple
canonical part of the original directed curve. -/
theorem recorded_part_of_raw_interval {p : RawCurve} {a b : unitInterval} (hab : a < b)
    (hinj : InjOn p (Icc a b)) :
    ∃ u v : ℝ, 0 ≤ u ∧ u < v ∧ v ≤ 1 ∧
      ((Curve.ofRaw p).part u v).Simple ∧
      ((Curve.ofRaw p).part u v).trace = p '' Icc a b := by
  have hL : 0 < Curve.clock p 1 := by
    rcases (clock_nonneg p 1).lt_or_eq with h | h
    · exact h
    have h0 := N6_2.const_of_clock_one h.symm a
    have h1 := N6_2.const_of_clock_one h.symm b
    exact (hab.ne (hinj ⟨le_rfl,hab.le⟩ ⟨hab.le,le_rfl⟩ (h0.trans h1.symm))).elim
  let u := (Phi p a : ℝ)
  let v := (Phi p b : ℝ)
  have huv : u < v := by
    refine lt_of_le_of_ne (Phi_mono p hab.le) ?_
    intro he
    exact hab.ne (hinj ⟨le_rfl,hab.le⟩ ⟨hab.le,le_rfl⟩ (eq_of_Phi_eq p hL (Subtype.ext he)))
  have hab' : 0 < (b : ℝ)-(a : ℝ) := sub_pos.2 hab
  let T (t : unitInterval) : unitInterval := ⟨a+((b : ℝ)-(a : ℝ))*t,affine_mem a.2 b.2 hab.le t.2⟩
  have hTc : Continuous T :=
    (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _
  have hTm : MapsTo T univ (Icc a b) := by
    intro t ht
    change (a : ℝ) ≤ (a : ℝ)+((b : ℝ)-(a : ℝ))*(t : ℝ) ∧
      (a : ℝ)+((b : ℝ)-(a : ℝ))*(t : ℝ) ≤ (b : ℝ)
    constructor <;> nlinarith [t.2.1,t.2.2]
  have hTi : Function.Injective T := by
    intro x y he
    apply Subtype.ext
    have hh := congrArg Subtype.val he
    change (a : ℝ)+((b : ℝ)-(a : ℝ))*(x : ℝ) =
      (a : ℝ)+((b : ℝ)-(a : ℝ))*(y : ℝ) at hh
    exact mul_left_cancel₀ hab'.ne' (add_left_cancel hh)
  let q : RawCurve := ⟨p ∘ T,p.continuous.comp hTc⟩
  have hqi : Function.Injective q :=
    fun x y he => hTi (hinj (hTm (mem_univ x)) (hTm (mem_univ y)) he)
  have hq : (Curve.ofRaw p).part u v = Curve.ofRaw q := by
    have h := part_ofRaw hL a.2 b.2 hab.le
    have hua : phr p (a : ℝ) = u := by unfold phr u; rw [projIcc_of_mem zero_le_one a.2]
    have hvb : phr p (b : ℝ) = v := by unfold phr v; rw [projIcc_of_mem zero_le_one b.2]
    rw [hua,hvb] at h
    rw [h]
    apply N17_2Chart.ofFun_eq
    intro t
    symm
    change p (projIcc 0 1 zero_le_one ((a : ℝ)+((b : ℝ)-(a : ℝ))*(t : ℝ))) = p (T t)
    rw [projIcc_of_mem zero_le_one (affine_mem a.2 b.2 hab.le t.2)]
  refine ⟨u,v,(Phi p a).2.1,huv,(Phi p b).2.2,by rw [hq]; exact simple_ofRaw hqi,?_⟩
  rw [hq,N15_3G1Cut.trace_ofRaw]
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨t,rfl⟩
    exact ⟨T t,hTm (mem_univ t),rfl⟩
  · rintro _ ⟨z,hz,rfl⟩
    let t : unitInterval := ⟨((z : ℝ)-(a : ℝ))/((b : ℝ)-(a : ℝ)),div_nonneg (sub_nonneg.2 hz.1) hab'.le,
      (div_le_one hab').2 (sub_le_sub_right (show (z : ℝ) ≤ (b : ℝ) from hz.2) (a : ℝ))⟩
    refine ⟨t,?_⟩
    change p (T t) = p z
    congr 1
    apply Subtype.ext
    change (a : ℝ)+((b : ℝ)-(a : ℝ))*(((z : ℝ)-(a : ℝ))/((b : ℝ)-(a : ℝ))) = (z : ℝ)
    rw [mul_div_cancel₀ _ hab'.ne']
    ring

/-- A monotone finite subdivision from zero to one covers every point
using a nondegenerate block, even if some adjacent times repeat. -/
theorem exists_nontrivial_block {m : ℕ} {t : ℕ → unitInterval} (h0 : t 0 = 0) (hm : t m = 1)
    (_hmono : Monotone t) (x : unitInterval) :
    ∃ n < m, t n < t (n+1) ∧ x ∈ Icc (t n) (t (n+1)) := by
  have hm0 : 0 < m := by
    by_contra! he
    have hm' : m = 0 := Nat.eq_zero_of_le_zero he
    rw [hm',h0] at hm
    exact zero_ne_one hm
  have h01 : (0 : unitInterval) < 1 := by change (0 : ℝ) < 1; norm_num
  by_cases hx : x = 0
  · subst x
    have hfind : ∃ j, (0 : unitInterval) < t j := ⟨m,hm.symm ▸ h01⟩
    let j := Nat.find hfind
    have hj := Nat.find_spec hfind
    change _ < t j at hj
    have hjm : j ≤ m := Nat.find_min' hfind (hm.symm ▸ h01)
    have hj0 : 0 < j := by
      by_contra! h
      have hj' : j = 0 := Nat.eq_zero_of_le_zero h
      rw [hj',h0] at hj
      exact lt_irrefl _ hj
    let n := j-1
    have hn : n+1 = j := Nat.sub_add_cancel hj0
    have hn0 : t n = 0 := by
      refine le_antisymm (not_lt.1 (Nat.find_min hfind (show n < j by omega))) (unitInterval.nonneg _)
    refine ⟨n,by omega,?_,?_⟩
    · rw [hn0,hn]; exact hj
    · rw [hn0,hn]; exact ⟨le_rfl,hj.le⟩
  · have hx' : 0 < x := lt_of_le_of_ne (unitInterval.nonneg _) (Ne.symm hx)
    have hfind : ∃ j, x ≤ t j := ⟨m,hm.symm ▸ unitInterval.le_one'⟩
    let j := Nat.find hfind
    have hj := Nat.find_spec hfind
    change x ≤ t j at hj
    have hjm : j ≤ m := Nat.find_min' hfind (hm.symm ▸ unitInterval.le_one')
    have hj0 : 0 < j := by
      by_contra! h
      have hj' : j = 0 := Nat.eq_zero_of_le_zero h
      rw [hj',h0] at hj
      exact hx'.not_ge hj
    let n := j-1
    have hn : n+1 = j := Nat.sub_add_cancel hj0
    have hnx : t n < x := lt_of_not_ge (Nat.find_min hfind (show n < j by omega))
    refine ⟨n,by omega,?_,?_⟩
    · rw [hn]; exact hnx.trans_le hj
    · rw [hn]; exact ⟨hnx.le,hj⟩

/-- A compact logarithmic traversal with a simple lift is covered by
finitely many actual simple canonical parts of the original curve. -/
theorem exists_finite_recorded_exp_parts {w : unitInterval → ℂ} (hw : Continuous w) (hwi : Function.Injective w)
    {p : RawCurve} (hp : ∀ t, p t = pt (Complex.exp (w t))) :
    ∃ S : Set (ℝ × ℝ), S.Finite ∧
      (∀ i ∈ S, 0 ≤ i.1 ∧ i.1 < i.2 ∧ i.2 ≤ 1 ∧ ((Curve.ofRaw p).part i.1 i.2).Simple) ∧
      (Curve.ofRaw p).trace = ⋃ i ∈ S, ((Curve.ofRaw p).part i.1 i.2).trace := by
  obtain ⟨m,t,h0,hmon,hm,hpart,-⟩ := N30_1ProjectionSplit.exists_finite_exp_cover hw hwi
  let Indices : Set ℕ := {n : ℕ | n < m ∧ t n < t (n+1)}
  have hI : Indices.Finite := (finite_lt_nat m).subset (fun n hn => hn.1)
  have hpinj (n : Indices) : InjOn p (Icc (t n) (t (n+1))) := by
    intro u hu v hv he
    exact hpart n n.2.1 hu hv (OnePoint.coe_injective ((hp u).symm.trans (he.trans (hp v))))
  choose u v hdata using fun n : Indices => recorded_part_of_raw_interval n.2.2 (hpinj n)
  let S := range (fun n : Indices => (u n,v n))
  letI := hI.fintype
  refine ⟨S,finite_range _,?_,?_⟩
  · rintro _ ⟨n,rfl⟩
    exact ⟨(hdata n).1,(hdata n).2.1,(hdata n).2.2.1,(hdata n).2.2.2.1⟩
  · rw [N15_3G1Cut.trace_ofRaw]
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨x,rfl⟩
      obtain ⟨j,hjm,hj,hx⟩ := exists_nontrivial_block h0 hm hmon x
      let n : Indices := ⟨j,hjm,hj⟩
      exact mem_iUnion₂.2 ⟨(u n,v n),mem_range_self n,(hdata n).2.2.2.2.symm ▸ mem_image_of_mem p hx⟩
    · rintro _ hz
      obtain ⟨_,⟨n,rfl⟩,hn⟩ := mem_iUnion₂.1 hz
      rw [(hdata n).2.2.2.2] at hn
      exact image_subset_range p _ hn

end IGBlueprint.Lib.N30_1RecordedBlocks
