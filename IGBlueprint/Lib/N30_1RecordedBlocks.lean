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

/-- A nondegenerate monotone finite subdivision covers its interval
using nondegenerate blocks, even if some adjacent times repeat. -/
theorem exists_nontrivial_block_between {m : ℕ} {t : ℕ → unitInterval}
    (h0m : t 0 < t m) (hmono : Monotone t) {x : unitInterval} (hx : x ∈ Icc (t 0) (t m)) :
    ∃ n < m, t n < t (n+1) ∧ x ∈ Icc (t n) (t (n+1)) := by
  by_cases he : x = t 0
  · subst x
    have hfind : ∃ j, t 0 < t j := ⟨m,h0m⟩
    let j := Nat.find hfind
    have hj := Nat.find_spec hfind
    change _ < t j at hj
    have hjm : j ≤ m := Nat.find_min' hfind h0m
    have hj0 : 0 < j := by
      by_contra! h
      have hj' : j = 0 := Nat.eq_zero_of_le_zero h
      rw [hj'] at hj
      exact lt_irrefl _ hj
    let n := j-1
    have hn : n+1 = j := Nat.sub_add_cancel hj0
    have hn0 : t n = t 0 := le_antisymm
      (not_lt.1 (Nat.find_min hfind (show n < j by omega))) (hmono (Nat.zero_le n))
    refine ⟨n,by omega,?_,?_⟩
    · rw [hn0,hn]; exact hj
    · rw [hn0,hn]; exact ⟨le_rfl,hj.le⟩
  · have hx' : t 0 < x := lt_of_le_of_ne hx.1 (Ne.symm he)
    have hfind : ∃ j, x ≤ t j := ⟨m,hx.2⟩
    let j := Nat.find hfind
    have hj := Nat.find_spec hfind
    change x ≤ t j at hj
    have hjm : j ≤ m := Nat.find_min' hfind hx.2
    have hj0 : 0 < j := by
      by_contra! h
      have hj' : j = 0 := Nat.eq_zero_of_le_zero h
      rw [hj'] at hj
      exact hx'.not_ge hj
    let n := j-1
    have hn : n+1 = j := Nat.sub_add_cancel hj0
    have hnx : t n < x := lt_of_not_ge (Nat.find_min hfind (show n < j by omega))
    refine ⟨n,by omega,?_,?_⟩
    · rw [hn]; exact hnx.trans_le hj
    · rw [hn]; exact ⟨hnx.le,hj⟩

/-- A subdivision from zero to one is the normalized specialization. -/
theorem exists_nontrivial_block {m : ℕ} {t : ℕ → unitInterval} (h0 : t 0 = 0) (hm : t m = 1)
    (hmono : Monotone t) (x : unitInterval) :
    ∃ n < m, t n < t (n+1) ∧ x ∈ Icc (t n) (t (n+1)) :=
  exists_nontrivial_block_between (by rw [h0,hm]; change (0 : ℝ) < 1; norm_num)
    hmono (by rw [h0,hm]; exact ⟨unitInterval.nonneg _,unitInterval.le_one'⟩)

/-- An arbitrary nondegenerate subdivided raw interval is exactly
covered by finitely many simple canonical parts of the original
record. -/
theorem exists_recorded_parts_of_subdivision {p : RawCurve} {t : ℕ → unitInterval} {m : ℕ}
    (hmono : Monotone t) (h0m : t 0 < t m)
    (hpart : ∀ n < m, InjOn p (Icc (t n) (t (n+1)))) :
    ∃ S : Set (ℝ × ℝ), S.Finite ∧
      (∀ i ∈ S, 0 ≤ i.1 ∧ i.1 < i.2 ∧ i.2 ≤ 1 ∧ ((Curve.ofRaw p).part i.1 i.2).Simple) ∧
      p '' Icc (t 0) (t m) = ⋃ i ∈ S, ((Curve.ofRaw p).part i.1 i.2).trace := by
  let Indices : Set ℕ := {n : ℕ | n < m ∧ t n < t (n+1)}
  have hI : Indices.Finite := (finite_lt_nat m).subset (fun n hn => hn.1)
  choose u v hdata using fun n : Indices => recorded_part_of_raw_interval n.2.2 (hpart n n.2.1)
  let S := range (fun n : Indices => (u n,v n))
  letI := hI.fintype
  refine ⟨S,finite_range _,?_,subset_antisymm ?_ ?_⟩
  · rintro _ ⟨n,rfl⟩
    exact ⟨(hdata n).1,(hdata n).2.1,(hdata n).2.2.1,(hdata n).2.2.2.1⟩
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨j,hjm,hj,hx'⟩ := exists_nontrivial_block_between h0m hmono hx
    let n : Indices := ⟨j,hjm,hj⟩
    exact mem_iUnion₂.2 ⟨(u n,v n),mem_range_self n,(hdata n).2.2.2.2.symm ▸ mem_image_of_mem p hx'⟩
  · rintro _ hz
    obtain ⟨_,⟨n,rfl⟩,hn⟩ := mem_iUnion₂.1 hz
    rw [(hdata n).2.2.2.2] at hn
    exact image_mono (Icc_subset_Icc (hmono (Nat.zero_le n)) (hmono (Nat.succ_le_of_lt n.2.1))) hn

/-- A simple compact logarithmic traversal on any increasing
subclock of a raw record yields an exact finite cover of that raw
subinterval by actual simple canonical parts. -/
theorem exists_recorded_translated_exp_parts_on_clock {w : unitInterval → ℂ}
    (hw : Continuous w) (hwi : Function.Injective w)
    {φ : unitInterval → unitInterval} (hφ : Continuous φ) (hφi : StrictMono φ)
    {p : RawCurve} {z : ℂ} (hp : ∀ t, p (φ t) = pt (Complex.exp (w t)+z)) :
    ∃ S : Set (ℝ × ℝ), S.Finite ∧
      (∀ i ∈ S, 0 ≤ i.1 ∧ i.1 < i.2 ∧ i.2 ≤ 1 ∧ ((Curve.ofRaw p).part i.1 i.2).Simple) ∧
      p '' Icc (φ 0) (φ 1) = ⋃ i ∈ S, ((Curve.ofRaw p).part i.1 i.2).trace := by
  obtain ⟨m,t,h0,hmon,hm,hpart,-⟩ := N30_1ProjectionSplit.exists_finite_exp_cover hw hwi
  have h0m : φ (t 0) < φ (t m) := by
    rw [h0,hm]
    exact hφi (show (0 : unitInterval) < 1 by change (0 : ℝ) < 1; norm_num)
  obtain ⟨S,hS,hvalid,hcover⟩ := exists_recorded_parts_of_subdivision (p := p)
    (t := φ ∘ t) (m := m) (hφi.monotone.comp hmon) h0m (by
      intro n hn
      have hImage : φ '' Icc (t n) (t (n+1)) = Icc (φ (t n)) (φ (t (n+1))) := by
        refine subset_antisymm ?_ (intermediate_value_Icc (hmon (Nat.le_succ n)) hφ.continuousOn)
        rintro _ ⟨x,hx,rfl⟩
        exact ⟨hφi.monotone hx.1,hφi.monotone hx.2⟩
      change InjOn p (Icc (φ (t n)) (φ (t (n+1))))
      rw [← hImage]
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
      exact congrArg φ (hpart n hn hx hy (add_right_cancel (OnePoint.coe_injective ((hp x).symm.trans (he.trans (hp y)))))))
  change p '' Icc (φ (t 0)) (φ (t m)) = _ at hcover
  rw [h0,hm] at hcover
  exact ⟨S,hS,hvalid,hcover⟩


/-- The centered specialization of the subclock theorem. -/
theorem exists_recorded_exp_parts_on_clock {w : unitInterval → ℂ}
    (hw : Continuous w) (hwi : Function.Injective w)
    {φ : unitInterval → unitInterval} (hφ : Continuous φ) (hφi : StrictMono φ)
    {p : RawCurve} (hp : ∀ t, p (φ t) = pt (Complex.exp (w t))) :
    ∃ S : Set (ℝ × ℝ), S.Finite ∧
      (∀ i ∈ S, 0 ≤ i.1 ∧ i.1 < i.2 ∧ i.2 ≤ 1 ∧ ((Curve.ofRaw p).part i.1 i.2).Simple) ∧
      p '' Icc (φ 0) (φ 1) = ⋃ i ∈ S, ((Curve.ofRaw p).part i.1 i.2).trace :=
  exists_recorded_translated_exp_parts_on_clock hw hwi hφ hφi (z := 0) (by simpa using hp)

/-- A compact logarithmic traversal with a simple lift is covered by
finitely many actual simple canonical parts of the original curve. -/
theorem exists_finite_recorded_exp_parts {w : unitInterval → ℂ} (hw : Continuous w) (hwi : Function.Injective w)
    {p : RawCurve} (hp : ∀ t, p t = pt (Complex.exp (w t))) :
    ∃ S : Set (ℝ × ℝ), S.Finite ∧
      (∀ i ∈ S, 0 ≤ i.1 ∧ i.1 < i.2 ∧ i.2 ≤ 1 ∧ ((Curve.ofRaw p).part i.1 i.2).Simple) ∧
      (Curve.ofRaw p).trace = ⋃ i ∈ S, ((Curve.ofRaw p).part i.1 i.2).trace := by
  obtain ⟨S,hS,hvalid,hcover⟩ := exists_recorded_exp_parts_on_clock hw hwi
    (φ := id) continuous_id strictMono_id hp
  have hI : Icc (0 : unitInterval) 1 = univ := by
    ext x
    exact ⟨fun _ => trivial,fun _ => ⟨unitInterval.nonneg _,unitInterval.le_one'⟩⟩
  change p '' Icc (0 : unitInterval) 1 = _ at hcover
  rw [hI,image_univ] at hcover
  exact ⟨S,hS,hvalid,N15_3G1Cut.trace_ofRaw p |>.trans hcover⟩

end IGBlueprint.Lib.N30_1RecordedBlocks
