import IGBlueprint.Lib.N28_2ClosureOpening
import IGBlueprint.Lib.N28_3EntranceBank

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex
open scoped Real

namespace IGBlueprint.Lib.N28_2
open N28_3

/-- The actual normalized initial record (as used in PlaneWindows,
rather than the unwrapped auxiliary circular word) has exactly
the singleton collision force on its charged side. The chosen
opposite anchoring strip is unforced. -/
theorem initial_closure_opening {p : Seed} (hp : p.good) {a : CircleWord}
    (ha : a∈reciprocalRecordSet p.ρ) {e : Side}
    (hGap : RMk.headV a+fullTurn-a.w=if e=Side.left then fullTurn else 0)
    {z : ℂ} (hz : 8<z.im) :
    let b : ℝ := if e=Side.left then 7/4 else -(7/4)
    let o := PlaneTurn.before a.w (RMk.headV a) p.ρ z 1 b
    o.a=a ∧ o.valid ∧ o.unforced ∧ o.interval=N29_2.unmarkedAnchorInterval 1 b ∧
      o.word=Word.one e 0 p.ρ := by
  let b : ℝ := if e=Side.left then 7/4 else -(7/4)
  let o := PlaneTurn.before a.w (RMk.headV a) p.ρ z 1 b
  let i : o.a.Idx := (0:Fin 1)
  have hlegal := legal_reciprocalRecord hp.2 ha
  have hWord : o.a=a := (reciprocalRecordSet_word ha).symm
  have hgap : o.a.gap i=if e=Side.left then fullTurn else 0 := by
    change RMk.headV a+2*Real.pi*(1:ℤ)-a.w=_
    simpa [fullTurn] using hGap
  have hcis : cis (RMk.headV a)=cis a.w := by
    cases e
    · have he : RMk.headV a=a.w := by simp at hGap;linarith
      rw [he]
    · have he : RMk.headV a=a.w-2*Real.pi := by simp [fullTurn] at hGap;linarith
      rw [he,PlaneTurn.cis_sub_two_pi]
  have hz' : 0<z.im := by linarith
  have hf : o.f 0=cis a.w := by
    have hz0 : z≠0 := fun he=>by simp [he] at hz'
    change cis a.w*star z/z*(0-z)/(0-star z)=cis a.w
    field_simp [hz0,star_ne_zero.2 hz0]
    ring
  have hloc : o.location i=0 := by
    change (o.inv (cis (RMk.headV a))).re=0
    rw [hcis,←hf,(N29_1.opening_inv_f_real o hz' 0).2]
    simp
  have hPole : cis (RMk.headV a)≠o.poleImage := by
    rw [hcis,←hf]
    exact (N29_1.opening_inv_f_real o hz' 0).1
  have hPivot := (N29_1.opening_pivot_spec a.w (RMk.headV a) p.ρ z 1 b hz').1
  have hReady : N29_2.openingReady a.w (RMk.headV a) p.ρ z 1 b := by
    refine ⟨hPole,?_,?_⟩
    · rw [show o.location (0:Fin 1)=0 from hloc]
      norm_num
    · change (o.a.gap i<o.pivot→b<0)∧(o.pivot<o.a.gap i→0<b)
      rw [hgap]
      cases e <;> simp [b] <;> linarith [hPivot.1,hPivot.2]
  have hb : |b|∈Ioo (3*(1:ℝ)/2) (2*1) := by cases e <;> norm_num [b]
  obtain ⟨hv,hu,hi⟩ := N29_2.openingReady_spec hlegal one_pos (by simpa using hz) hb hReady
  have hlist : List.ofFn (fun j : o.a.Idx=>j)=[i] := by
    change List.ofFn (fun j : Fin 1=>j)=[0]
    simp [List.ofFn_succ]
  have hρ : o.a.ρ i=p.ρ := rfl
  refine ⟨hWord,hv,hu,hi,?_⟩
  change o.word=Word.one e 0 p.ρ
  unfold Opening.word
  rw [hlist,List.reverse_singleton]
  cases e
  · have hl : o.pivot<o.a.gap i := by rw [hgap];exact hPivot.2
    have hr : ¬o.a.gap i<o.pivot := not_lt_of_ge hl.le
    simp [hl,hr,hloc,hρ,Word.one,Side.select]
  · have hr : o.a.gap i<o.pivot := by rw [hgap];exact hPivot.1
    have hl : ¬o.pivot<o.a.gap i := not_lt_of_ge hr.le
    simp [hl,hr,hloc,hρ,Word.one,Side.select]

end IGBlueprint.Lib.N28_2
