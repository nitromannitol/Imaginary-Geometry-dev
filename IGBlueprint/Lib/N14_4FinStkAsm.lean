import IGBlueprint.Lib.N14_4FinStkFib
import IGBlueprint.Lib.N14_4ChartLaw

/-!
# Node 14.4, step 5: the assembly

`grow`: the condition of a line may be enlarged by all the lines on the far side of a line `z` which is already in the condition.
`stackLaw_of`: the parts give the law of the stack.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N14_4FinStk
open IGBlueprint

variable {k : ℝ} {w : Word} {n : ℕ}

/-- Two parts are glued. -/
theorem part_union {s t : Set (Fin n)} (a : Fin n → Curve) : part (s ∪ t) a = part (s ∪ t) (fun m => if m ∈ s then part s a m else part t a m) := by
  funext m
  by_cases h1 : m ∈ s <;> by_cases h2 : m ∈ t <;> simp [part, h1, h2]

/-- The law of the line `i` given the lines in `s` is the resampling law. -/
def Q (k : ℝ) (w : Word) {n : ℕ} (i : Fin n) (s : Set (Fin n)) : Prop :=
  Given (fld k w n) (fun h => part s (stk k w n h)) (fun h => stk k w n h i) (resample k w i)

theorem resample_congr (i : Fin n) {a b : Fin n → Curve} (h : ∀ m : Fin n, m.val + 1 = i.val ∨ i.val + 1 = m.val → a m = b m) :
    resample k w i a = resample k w i b := by
  have a1 : (if 0 < i.val then a ⟨i.val-1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ else alongRay .left) =
      if 0 < i.val then b ⟨i.val-1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ else alongRay .left := by
    split_ifs with h0
    · exact h _ (.inl (Nat.sub_add_cancel h0))
    · rfl
  have a2 : (if h : i.val+1 < n then a ⟨i.val+1,h⟩ else alongRay .right) = if h : i.val+1 < n then b ⟨i.val+1,h⟩ else alongRay .right := by
    split_ifs with h0
    · exact h _ (.inr rfl)
    · rfl
  unfold resample
  rw [a1, a2]

theorem grow_of (hk : 0 < k) (hw : w.ordered) {i z : Fin n} {s t : Set (Fin n)} (hz : z ∈ s)
    (hnb : ∀ m : Fin n, m.val + 1 = i.val ∨ i.val + 1 = m.val → m ∈ s)
    (hi : ∀ᵐ c ∂(fld k w n).map (fun h => stk k w n h z), IndepFun (fun h => part t (stk k w n h))
      (fun h => (part s (stk k w n h), stk k w n h i)) (fib k w n z c))
    (h : Q k w i s) : Q k w i (s ∪ t) := by
  have := isProb k w n
  have mS := stk_measurable hk hw n (k := k) (w := w)
  have mi := stk_meas hk hw n i
  have ms := (part_meas s).comp mS
  have mt := (part_meas t).comp mS
  have ez : (fun a : Fin n → Curve => a z) ∘ (fun h => part s (stk k w n h)) = fun h => stk k w n h z := by
    funext h; simp [part, hz]
  have h1 := weaken (T := fun a : Fin n → Curve => a z) ms mi (measurable_pi_apply z) mt
    (N14_4.ae_given_condDistrib ms mi (measurable_pi_apply z) h) h (by
      change ∀ᵐ c ∂(fld k w n).map ((fun a : Fin n → Curve => a z) ∘ fun h => part s (stk k w n h)), IndepFun _ _
        (condDistrib id ((fun a : Fin n → Curve => a z) ∘ fun h => part s (stk k w n h)) (fld k w n) c)
      rw [ez]; exact hi)
  let T : (Fin n → Curve) × (Fin n → Curve) → Fin n → Curve := fun x m => if m ∈ s then x.1 m else part t x.2 m
  have mT : Measurable T := measurable_pi_iff.2 fun m => by
    by_cases hm : m ∈ s
    · simp only [T, hm, ite_true]; exact (measurable_pi_apply m).comp measurable_fst
    · simp only [T, hm, ite_false]; exact ((measurable_pi_apply m).comp (part_meas t)).comp measurable_snd
  have h2 := N14_4.given_coarsen (T := T) (ms.prodMk mt) mi mT (K := resample k w i) (by
    have e : (resample k w i) ∘ T = fun x => resample k w i x.1 := by
      funext x
      exact resample_congr i fun m hm => by simp [T, hnb m hm]
    rw [e]; exact h1)
  have e : (T ∘ fun h => (part s (stk k w n h), part t (stk k w n h))) = fun h => part (s ∪ t) (stk k w n h) := by
    funext h m
    by_cases h1 : m ∈ s <;> by_cases h2 : m ∈ t <;> simp [T, part, h1, h2]
  unfold Q; rw [← e]; exact h2

/-- A function of a part. -/
theorem part_part {s t : Set (Fin n)} (h : s ⊆ t) (a : Fin n → Curve) : part s (part t a) = part s a := by
  funext m
  by_cases hm : m ∈ s <;> simp [part, hm]
  intro h'; exact absurd (h hm) h'

/-- The lines right of `z` are added; `i` is left of `z`. -/
theorem grow_right (hk : 0 < k) (hS : Sides k) (hw : w.legal) {i z : Fin n} {s : Set (Fin n)} (hz : z ∈ s) (hiz : i < z)
    (hs : ∀ m ∈ s, m ≤ z) (hnb : ∀ m : Fin n, m.val + 1 = i.val ∨ i.val + 1 = m.val → m ∈ s) (h : Q k w i s) :
    Q k w i (s ∪ {m | z < m}) := by
  refine grow_of hk hw.1 hz hnb ?_ h
  have := isProb k w n
  filter_upwards [hS w hw n z, fib_eval (P := fld k w n) (stk_meas hk hw.1 n z)] with c h1 h2
  let g : (Fin n → Curve) → (Fin n → Curve) × Curve := fun a => (part s (fun m => if m = z then c else a m), a i)
  have hg : Measurable g := by
    refine ((part_meas s).comp (measurable_pi_iff.2 fun m => ?_)).prodMk (measurable_pi_apply i)
    by_cases hm : m = z
    · simp only [hm, ite_true]; exact measurable_const
    · simp only [hm, ite_false]; exact measurable_pi_apply m
  refine ((h1.comp hg measurable_id).symm).congr (ae_of_all _ fun _ => rfl) (h2.mono fun h a => ?_)
  show g (part {m | m < z} (stk k w n h)) = _
  refine Prod.ext (funext fun m => ?_) ?_
  · by_cases hm : m ∈ s
    · by_cases hmz : m = z
      · subst hmz; simp [g, part, hm, a]
      · have : m < z := lt_of_le_of_ne (hs m hm) hmz
        simp [g, part, hm, hmz, this]
    · simp [g, part, hm]
  · simp [g, part, hiz]

/-- The lines left of `z` are added; `i` is right of `z`. -/
theorem grow_left (hk : 0 < k) (hS : Sides k) (hw : w.legal) {i z : Fin n} {s : Set (Fin n)} (hz : z ∈ s) (hiz : z < i)
    (hs : ∀ m ∈ s, z ≤ m) (hnb : ∀ m : Fin n, m.val + 1 = i.val ∨ i.val + 1 = m.val → m ∈ s) (h : Q k w i s) :
    Q k w i (s ∪ {m | m < z}) := by
  refine grow_of hk hw.1 hz hnb ?_ h
  have := isProb k w n
  filter_upwards [hS w hw n z, fib_eval (P := fld k w n) (stk_meas hk hw.1 n z)] with c h1 h2
  let g : (Fin n → Curve) → (Fin n → Curve) × Curve := fun a => (part s (fun m => if m = z then c else a m), a i)
  have hg : Measurable g := by
    refine ((part_meas s).comp (measurable_pi_iff.2 fun m => ?_)).prodMk (measurable_pi_apply i)
    by_cases hm : m = z
    · simp only [hm, ite_true]; exact measurable_const
    · simp only [hm, ite_false]; exact measurable_pi_apply m
  refine (h1.comp measurable_id hg).congr (ae_of_all _ fun _ => rfl) (h2.mono fun h a => ?_)
  show g (part {m | z < m} (stk k w n h)) = _
  refine Prod.ext (funext fun m => ?_) ?_
  · by_cases hm : m ∈ s
    · by_cases hmz : m = z
      · subst hmz; simp [g, part, hm, a]
      · have : z < m := lt_of_le_of_ne (hs m hm) (Ne.symm hmz)
        simp [g, part, hm, hmz, this]
    · simp [g, part, hm]
  · simp [g, part, hiz]

/-- The condition as a part of the stack. -/
theorem base_of {X : Type} [MeasurableSpace X] [StandardBorelSpace X] (hk : 0 < k) (hw : w.ordered) {i : Fin n} {s : Set (Fin n)}
    {φ : (Fin n → Curve) → X} (hφ : Measurable φ) {A : X → Fin n → Curve} (hA : Measurable A) (e : ∀ a, A (φ a) = part s a)
    (e' : ∀ a, φ (part s a) = φ a) {K : X → Measure Curve} (eK : ∀ a, K (φ a) = resample k w i a)
    (h : Given (fld k w n) (fun h => φ (stk k w n h)) (fun h => stk k w n h i) K) : Q k w i s := by
  have := isProb k w n
  have g := N14_4.given_transform (hφ.comp (stk_measurable hk hw n)) (stk_meas hk hw n i) h (A := A) (B := φ) (C := id) hA measurable_id
    (ae_of_all _ fun h => by show φ (A (φ (stk k w n h))) = φ (stk k w n h); rw [e, e'])
  have e1 : A ∘ (φ ∘ stk k w n) = fun h => part s (stk k w n h) := funext fun h => e _
  have e2 : (fun a => (K (φ a)).map id) = resample k w i := funext fun a => by rw [Measure.map_id, eK]
  rw [e2] at g
  unfold Q; rw [← e1]; exact g

theorem one_part (j : Fin n) : ∃ A : Curve → Fin n → Curve, Measurable A ∧ ∀ a : Fin n → Curve, A (a j) = part {j} a := by
  refine ⟨fun x m => if m = j then x else Curve.const (pt 0), measurable_pi_iff.2 fun m => ?_, fun a => funext fun m => ?_⟩
  · by_cases hm : m = j
    · simp only [hm, ite_true]; exact measurable_id
    · simp only [hm, ite_false]; exact measurable_const
  · by_cases hm : m = j
    · subst hm; simp [part]
    · simp [part, hm]

theorem two_part (l r : Fin n) : ∃ A : Curve × Curve → Fin n → Curve, Measurable A ∧ ∀ a : Fin n → Curve, A (a l, a r) = part {l, r} a := by
  refine ⟨fun x m => if m = l then x.1 else if m = r then x.2 else Curve.const (pt 0), measurable_pi_iff.2 fun m => ?_,
    fun a => funext fun m => ?_⟩
  · by_cases hm : m = l
    · simp only [hm, ite_true]; exact measurable_fst
    · by_cases hm' : m = r
      · simp only [hm, hm', ite_true, ite_false]; split_ifs; exacts [measurable_fst, measurable_snd]
      · simp only [hm, hm', ite_false]; exact measurable_const
  · by_cases hm : m = l
    · subst hm; simp [part]
    · by_cases hm' : m = r
      · subst hm'; simp [part, hm]
      · simp [part, hm, hm']

/-- All the other lines. -/
theorem site_of (hk : 0 < k) (hS : Sides k) (h1 : EndL k) (h2 : EndR k) (h3 : Inner k) (hw : w.legal) (hn : 2 ≤ n) (i : Fin n) :
    Q k w i {m | m ≠ i} := by
  by_cases h0 : i.val = 0
  · let j : Fin n := ⟨1, by omega⟩
    obtain ⟨A, hA, e⟩ := one_part j
    have q := base_of (s := {j}) hk hw.1 (measurable_pi_apply j) hA e (fun a => by simp [part]) (i := i)
      (K := fun y => shoreLaw k w (alongRay .left) y true false) (fun a => by
        have a1 : ¬ 0 < i.val := by omega
        have a2 : i.val + 1 < n := by omega
        have a3 : i.val + 1 ≠ n := by omega
        have a4 : (⟨i.val + 1, a2⟩ : Fin n) = j := Fin.ext (by show i.val + 1 = 1; omega)
        simp only [resample, h0, lt_irrefl, ite_false, decide_true]
        have a5 : 0 + 1 < n := by omega
        have a6 : ¬ (0 + 1 = n) := by omega
        simp only [a5, a6, dite_true, decide_false]; rfl) (h1 w hw n i j h0 rfl)
    have g := grow_right hk hS hw (z := j) (mem_singleton _) (by rw [Fin.lt_def]; show i.val < 1; omega)
      (fun m hm => (mem_singleton_iff.1 hm).le) (fun m hm => mem_singleton_iff.2 (Fin.ext (by show m.val = 1; omega))) q
    convert g using 1
    ext m
    simp only [mem_ofPred_eq, mem_union, mem_singleton_iff, Fin.ext_iff, ne_eq, Fin.lt_def]
    show ¬ m.val = i.val ↔ m.val = 1 ∨ 1 < m.val
    omega
  by_cases hl : i.val + 1 = n
  · let j : Fin n := ⟨i.val - 1, by omega⟩
    have hj : j.val + 1 = i.val := by show i.val - 1 + 1 = i.val; omega
    obtain ⟨A, hA, e⟩ := one_part j
    have q := base_of (s := {j}) hk hw.1 (measurable_pi_apply j) hA e (fun a => by simp [part]) (i := i)
      (K := fun x => shoreLaw k w x (alongRay .right) false true) (fun a => by
        have a1 : 0 < i.val := by omega
        have a2 : ¬ i.val + 1 < n := by omega
        simp only [resample, h0, a1, hl, lt_irrefl, ite_true, dite_false, decide_true, decide_false]; rfl) (h2 w hw n j i hj hl)
    have g := grow_left hk hS hw (z := j) (mem_singleton _) (by rw [Fin.lt_def]; omega)
      (fun m hm => (mem_singleton_iff.1 hm).ge) (fun m hm => mem_singleton_iff.2 (Fin.ext (by have := m.2; omega))) q
    convert g using 1
    ext m
    simp only [mem_ofPred_eq, mem_union, mem_singleton_iff, Fin.ext_iff, ne_eq, Fin.lt_def]
    have := m.2
    omega
  have hin : i.val + 1 < n := by have := i.2; omega
  let l : Fin n := ⟨i.val - 1, by omega⟩
  let r : Fin n := ⟨i.val + 1, hin⟩
  have hl' : l.val + 1 = i.val := by show i.val - 1 + 1 = i.val; omega
  have hr' : i.val + 1 = r.val := rfl
  obtain ⟨A, hA, e⟩ := two_part l r
  have q := base_of (s := {l, r}) hk hw.1 (φ := fun a => (a l, a r)) ((measurable_pi_apply l).prodMk (measurable_pi_apply r)) hA e
    (fun a => by simp [part]) (i := i) (K := fun x => shoreLaw k w x.1 x.2 false false) (fun a => by
      have a1 : 0 < i.val := by omega
      simp only [resample, h0, a1, hl, hin, ite_true, dite_true, decide_false]; rfl) (h3 w hw n l i r hl' hr')
  have g := grow_right hk hS hw (z := r) (mem_insert_of_mem _ (mem_singleton _)) (by rw [Fin.lt_def]; omega)
    (fun m hm => by
      rcases hm with rfl | hm
      · rw [Fin.le_def]; omega
      · exact (mem_singleton_iff.1 hm).le)
    (fun m hm => hm.elim (fun a => .inl (Fin.ext (by omega))) fun a => .inr (Fin.ext (by omega))) q
  have g' := grow_left hk hS hw (z := l) (.inl (mem_insert _ _)) (by rw [Fin.lt_def]; omega)
    (fun m hm => by
      rcases hm with (rfl | hm) | hm
      · exact le_rfl
      · rw [mem_singleton_iff.1 hm, Fin.le_def]; omega
      · have : r < m := hm
        rw [Fin.lt_def] at this
        rw [Fin.le_def]; omega)
    (fun m hm => .inl (hm.elim (fun a => .inl (Fin.ext (by omega))) fun a => .inr (Fin.ext (by omega)))) g
  convert g' using 1
  ext m
  simp only [mem_ofPred_eq, mem_union, mem_insert_iff, mem_singleton_iff, Fin.ext_iff, ne_eq, Fin.lt_def]
  omega

/-- **The assembly.** -/
theorem stackLaw_of (hk : 0 < k) (hO : OrderAll k) (hS : Sides k) (h1 : EndL k) (h2 : EndR k) (h3 : Inner k) : StackLaw k := by
  intro w hw n hn
  have := isProb k w n
  have mS := stk_measurable hk hw.1 n (k := k) (w := w)
  refine ⟨(Measure.isProbabilityMeasure_map_iff mS.aemeasurable).2 this, ?_, fun i => ?_⟩
  · refine AeFactor.ae_map_of_ae mS (ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_)
    by_cases hij : i < j
    · exact (hO w hw n i j hij).mono fun h a _ => a
    · exact ae_of_all _ fun h a => absurd a hij
  · refine N14_1.given_map mS (N14_4.measurable_eraseAt i) (measurable_pi_apply i) ?_
    have h := site_of hk hS h1 h2 h3 hw hn i
    have e : (fun h => part {m | m ≠ i} (stk k w n h)) = eraseAt i ∘ stk k w n := by
      funext h m
      by_cases hm : m = i
      · subst hm; simp [part, eraseAt]
      · simp [part, eraseAt, hm]
    unfold Q at h; rw [e] at h; exact h

end IGBlueprint.Lib.N14_4FinStk
