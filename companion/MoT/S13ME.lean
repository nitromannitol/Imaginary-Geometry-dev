import MoT.S13MD
import MoT.Sk13Def

/-!
# 13.M, part E: positions on the outer bank of the pieces are positions on the bank of the ambient chain (`outer_pos`)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped ENNReal Classical

namespace MoT.S13M

open MoT.Anc MoT.Sk13 MoT.S13C0

variable {γ : ℝ} {q : RawChain (Dec hWin 1)} {f : CutData} {σ : Side} {G : ℕ → ℝ → ℝ}

theorem Lists.isSome (hd : Lists γ q σ f) {m : ℕ} (hm : (f.out m).isSome) : (forget q (f.idx m)).isSome := by
  obtain ⟨l, h, c, e, -⟩ := hd.entry hm
  rw [forget_isSome, e]; rfl

/-- One piece: its outer length is the length of its part of the bank. -/
theorem piece_part (hd : Lists γ q σ f) (hO : OuterLen γ q f σ) (hR : Rays f σ G) {m : ℕ} (hm : (f.out m).isSome) {B : Set ℝ}
    (hB : B ⊆ Ioi 0) (hc : B.OrdConnected) :
    MeasurableSet (G m '' B) ∧ bankLen γ (fieldAt f.out m) σ B = allBanks γ (forget q) σ ({f.idx m} ×ˢ (G m '' B)) := by
  have meas : MeasurableSet (G m '' B) := (hc.isPreconnected.image _ ((hR.cont m hm).mono hB)).ordConnected.measurableSet
  refine ⟨meas, ?_⟩
  obtain ⟨l, h, c, e, hp, hg⟩ := hd.entry hm
  obtain ⟨⟨l', g⟩, hg'⟩ := Option.isSome_iff_exists.1 hm
  have hgg : fieldAt f.out m = g := by simp [fieldAt, hg']
  have hpos : G m '' B ⊆ Ioi 0 := by rintro _ ⟨x, hx, rfl⟩; exact hR.pos m hm x (hB hx)
  rw [allBanks_slice (hd.isSome hm) meas, hgg, hO.outer m l' g hg' l h c e B hB hc.measurableSet, fieldAt_forget e, S13O.bankLen_apply γ h σ hpos meas]
  congr 1
  ext v
  constructor
  · rintro ⟨x, hx, h1⟩
    rw [hR.eq m hm x (hB hx)] at h1
    exact ⟨_, ⟨x, hx, rfl⟩, S13O.realPt_inj h1⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, hR.eq m hm x (hB hx)⟩

/-- The part of piece `m'` before the point `x` of piece `m`. -/
def part (p : RawChain HField) (m : ℕ) (x : ℝ) (m' : ℕ) : Set ℝ := {y | (m', y) ∈ upTo p m x}

theorem part_pos (p : RawChain HField) (m : ℕ) (x : ℝ) (m' : ℕ) : part p m x m' ⊆ Ioi 0 := fun _ h => h.1

theorem part_ord (p : RawChain HField) (m : ℕ) (x : ℝ) (m' : ℕ) : (part p m x m').OrdConnected :=
  ⟨fun _ ha _ hb _ hz => ⟨lt_of_lt_of_le ha.1 hz.1, ha.2.1, hb.2.2.imp id fun h => ⟨h.1, hz.2.trans h.2⟩⟩⟩

theorem part_empty {p : RawChain HField} {m m' : ℕ} (x : ℝ) (h : ¬ (p m').isSome) : part p m x m' = ∅ :=
  eq_empty_of_forall_notMem fun _ hy => h hy.2.1

theorem pos_parts {p : RawChain HField} {m : ℕ} (hm : (p m).isSome) (x : ℝ) :
    bankPos γ p σ m x = ∑' m', bankLen γ (fieldAt p m') σ (part p m x m') := by
  have h1 : ∀ m', (p m').isSome → MeasurableSet ({m'} ×ˢ part p m x m') := fun m' _ => (measurableSet_singleton _).prod (part_ord p m x m').measurableSet
  have e : upTo p m x = ⋃ m', {m'} ×ˢ part p m x m' := by
    ext ⟨j, y⟩
    simp only [mem_iUnion, mem_prod, mem_singleton_iff]
    exact ⟨fun h => ⟨j, rfl, h⟩, fun ⟨_, h, h'⟩ => by subst h; exact h'⟩
  rw [pos_allBanks hm, e, measure_iUnion]
  · refine tsum_congr fun m' => ?_
    by_cases h : (p m').isSome
    · exact allBanks_slice h (part_ord p m x m').measurableSet
    · rw [part_empty x h, prod_empty, measure_empty, measure_empty]
  · exact fun i j hij => disjoint_left.2 fun z h1 h2 => hij ((mem_singleton_iff.1 h1.1).symm.trans h2.1)
  · exact fun m' => (measurableSet_singleton _).prod (part_ord p m x m').measurableSet

/-- The points of the contacts of all chords with the bank `σ`. -/
def touch (q : RawChain (Dec hWin 1)) (σ : Side) : Set (ℕ × ℝ) :=
  {z | 0 < z.2 ∧ (forget q z.1).isSome ∧ realPt (σ.sign * z.2) ∈ (curveAt q z.1 0).trace}

theorem curveAt_eq {i : ℕ} {l : ℝ} {h : HField} {c : _root_.Fin 1 → Curve} (e : q i = some (l, h, c)) : curveAt q i 0 = c 0 := by
  simp [curveAt, e]

theorem touch_null (hO : OuterLen γ q f σ) : allBanks γ (forget q) σ (touch q σ) = 0 := by
  let K : ℕ → Set ℝ := fun j => {z | realPt (σ.sign * z) ∈ (curveAt q j 0).trace}
  have hK : ∀ j, MeasurableSet (K j) := fun j =>
    ((N9_8.isClosed_trace _).preimage (S13O.isInducing_realPt.continuous.comp (continuous_const.mul continuous_id))).measurableSet
  refine measure_mono_null (t := ⋃ j, if (forget q j).isSome then {j} ×ˢ (K j ∩ Ioi 0) else ∅) (fun z hz => mem_iUnion.2 ⟨z.1, ?_⟩)
    (measure_iUnion_null fun j => ?_)
  · rw [ite_eq_left hz.2.1]; exact ⟨rfl, hz.2.2, hz.1⟩
  · split_ifs with hs
    · obtain ⟨⟨l, h, c⟩, e⟩ := Option.isSome_iff_exists.1 ((forget_isSome q j) ▸ hs)
      have hm := (hK j).inter (measurableSet_Ioi (a := (0 : ℝ)))
      rw [allBanks_slice hs hm, fieldAt_forget e, S13O.bankLen_apply γ h σ inter_subset_right hm]
      refine measure_mono_null ?_ (hO.contact j l h c e)
      rintro _ ⟨z, ⟨hz, -⟩, rfl⟩
      rw [← curveAt_eq e]; exact hz
    · exact measure_empty

/-- **Positions on the outer bank.** -/
theorem outer_pos (hd : Lists γ q σ f) (hl : Labelled q) (hG : Chords q) (hO : OuterLen γ q f σ) {m : ℕ} {x x' : ℝ}
    (hm : (f.out m).isSome) (hx : 0 < x) (e : (f.piece m).F (realPt (σ.sign * x)) = realPt (σ.sign * x')) :
    bankPos γ f.out σ m x = bankPos γ (forget q) σ (f.idx m) x' := by
  obtain ⟨G, hR⟩ := hd.rays
  have ex : G m x = x' := sign_real_inj ((hR.eq m hm x hx).symm.trans e)
  let S : ℕ → Set (ℕ × ℝ) := fun m' => {f.idx m'} ×ˢ (G m' '' part f.out m x m')
  have hS : ∀ m', MeasurableSet (S m') ∧ bankLen γ (fieldAt f.out m') σ (part f.out m x m') = allBanks γ (forget q) σ (S m') := fun m' => by
    by_cases h : (f.out m').isSome
    · have := piece_part hd hO hR h (part_pos f.out m x m') (part_ord f.out m x m')
      exact ⟨(measurableSet_singleton _).prod this.1, this.2⟩
    · simp only [S, part_empty x h, image_empty, prod_empty, measure_empty]; exact ⟨MeasurableSet.empty, trivial⟩
  have hSd : Pairwise (Function.onFun Disjoint S) := by
    rintro m₁ m₂ hne
    refine disjoint_left.2 ?_
    rintro z ⟨hz1, y₁, hy₁, e₁⟩ ⟨hz2, y₂, hy₂, e₂⟩
    have hi : f.idx m₁ = f.idx m₂ := (mem_singleton_iff.1 hz1).symm.trans hz2
    have ee : G m₁ y₁ = G m₂ y₂ := e₁.trans e₂.symm
    rcases hd.tri hl hG hy₁.2.1 hy₂.2.1 with h | h | h
    · exact hne h
    · exact hd.clash hl hG hR hy₂.2.1 hy₁.2.1 hy₂.1 hy₁.1 hi.symm ee.ge (hd.lab_of_bef hy₁.2.1 hy₂.2.1 h)
    · exact hd.clash hl hG hR hy₁.2.1 hy₂.2.1 hy₁.1 hy₂.1 hi ee.le (hd.lab_of_bef hy₂.2.1 hy₁.2.1 h)
  have hi := hd.isSome hm
  rw [pos_parts hm, tsum_congr fun m' => (hS m').2, ← measure_iUnion hSd fun m' => (hS m').1, pos_allBanks hi]
  refine le_antisymm (measure_mono ?_) ?_
  · rintro ⟨j, v⟩ hz
    obtain ⟨m₁, hj, y, hy, e₁⟩ := mem_iUnion.1 hz
    obtain rfl : j = f.idx m₁ := hj
    obtain rfl : G m₁ y = v := e₁
    refine ⟨hR.pos m₁ hy.2.1 y hy.1, hd.isSome hy.2.1, ?_⟩
    rw [forget_lab, forget_lab]
    by_cases h : lab q (f.idx m₁) < lab q (f.idx m)
    · exact .inl h
    · have h2 : f.idx m₁ = f.idx m := by
        rcases hy.2.2 with h2 | h2
        · exact (((hd.2.2.2 m₁ m hy.2.1 hm).1 h2).resolve_left h).1
        · exact congrArg _ h2.1
      refine .inr ⟨h2, ?_⟩
      show G m₁ y ≤ x'
      rw [← ex]
      rcases hy.2.2 with h3 | ⟨h3, h4⟩
      · exact not_lt.1 fun h => hd.clash hl hG hR hm hy.2.1 hx hy.1 h2.symm h.le h3
      · have h3 : m₁ = m := h3
        subst h3
        exact (hR.mono _ hm).monotoneOn hy.1 hx h4
  · refine (measure_mono (t := (⋃ m', S m') ∪ touch q σ) fun z hz => ?_).trans ((measure_union_le _ _).trans (by rw [touch_null hO, add_zero]))
    by_cases hz' : z ∈ touch q σ
    · exact .inr hz'
    refine .inl ?_
    obtain ⟨⟨l, h, c⟩, e₁⟩ := Option.isSome_iff_exists.1 ((forget_isSome q z.1) ▸ hz.2.1)
    obtain ⟨m₁, y, h1, hy, hi', hzy⟩ := hd.reach hG hR e₁ hz.1 fun h => hz' ⟨hz.1, hz.2.1, by rwa [curveAt_eq e₁]⟩
    refine mem_iUnion.2 ⟨m₁, hi'.symm, y, ⟨hy, h1, ?_⟩, hzy⟩
    have hz2 := hz.2.2
    rw [forget_lab, forget_lab, ← hi'] at hz2
    show lab f.out m₁ < lab f.out m ∨ m₁ = m ∧ y ≤ x
    rcases hz2 with h2 | ⟨h2, h3⟩
    · exact .inl ((hd.2.2.2 m₁ m h1 hm).2 (.inl h2))
    · rw [← hzy, ← ex] at h3
      rcases hd.tri hl hG h1 hm with rfl | h4 | h4
      · exact .inr ⟨rfl, ((hR.mono _ hm).le_iff_le hy hx).1 h3⟩
      · exact .inl (hd.lab_of_bef h1 hm h4)
      · exact absurd (hd.lab_of_bef hm h1 h4) (hd.clash hl hG hR h1 hm hy hx h2 h3)

end MoT.S13M
