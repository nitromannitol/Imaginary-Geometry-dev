import IGBlueprint.S34InwardData
import IGBlueprint.Lib.N34_2_VisitLevels
import IGBlueprint.Lib.N34_2_LevelRead

/-! First successful survey label below a fixed cut (node 34.2, card 29). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N34_2

variable {p : Seed} {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]

theorem First (P : Measure Ω) (d : InwardSurvey p Ω Y) (hd : d.valid P) (j : ℕ) (s : ℝ) (n i : ℕ) (hi : i ≤ n) :
    let E := fun (n i : ℕ) => {x | x ∈ d.active i ∧ d.s i x < s ∧ ∀ l ≤ n, x ∈ d.active l →
      d.time i x < d.time l x ∨ (d.time i x = d.time l x ∧ i ≤ l)}
    Known (d.law P i) (observed (d.Z i)) (E n i) ∧
      ∀ᵐ x ∂P, ∀ᶠ m in atTop, ∃! l, l ≤ m ∧ x ∈ E m l := by
  intro E
  refine ⟨?_, ?_⟩
  · have ha : NullMeasurableSet (d.active i) P := (hd.2.2 i).1
    obtain ⟨-, f, hf, hfe⟩ := LevelRead P d hd i
    have hg : ∀ l, ∃ g, Measurable g ∧ ∀ᵐ x ∂d.law P i, g (d.Z i x) = d.earlier i l x :=
      fun l => ((hd.2.2 i).2.2.2.2.2.1 l).2
    choose g hgm hge using hg
    let r := fun o : Option ((ℝ × Y × CircleWord) × ℤ × ℤ) => o.elim 0 (fun y => y.1.1)
    refine ⟨d.Z i ⁻¹' {z | f z < s ∧ ∀ l ≤ n,
        g l z = none ∨ (r (g l z) = z.1 ∧ i ≤ l)}, ⟨_, ?_, rfl⟩, ?_⟩
    · have hr : Measurable r := by
        intro S hS
        have e : r ⁻¹' S = (if (0:ℝ) ∈ S then {none} else ∅) ∪ some '' ((fun y => y.1.1) ⁻¹' S) := by
          ext o
          cases o with
          | none => by_cases h : (0:ℝ) ∈ S <;> simp [r, h]
          | some y => by_cases h : (0:ℝ) ∈ S <;> simp [r, h]
        rw [e]
        have hn : MeasurableSet ({none} : Set (Option ((ℝ × Y × CircleWord) × ℤ × ℤ))) :=
          MeasurableSpace.measurableSet_generateFrom (mem_insert _ _)
        refine MeasurableSet.union (by split_ifs <;> simp [hn]) ?_
        exact MeasurableSpace.measurableSet_generateFrom (mem_insert_of_mem _
          ⟨_, (measurable_fst.comp measurable_fst) hS, rfl⟩)
      have hn : MeasurableSet ({none} : Set (Option ((ℝ × Y × CircleWord) × ℤ × ℤ))) :=
        MeasurableSpace.measurableSet_generateFrom (mem_insert _ _)
      have e : {z : ℝ × Y × CircleWord | f z < s ∧ ∀ l ≤ n,
          g l z = none ∨ (r (g l z) = z.1 ∧ i ≤ l)} = {z | f z < s} ∩ ⋂ l, ⋂ (_ : l ≤ n),
            ((g l ⁻¹' {none}) ∪ ({z | r (g l z) = z.1} ∩ {_z | i ≤ l})) := by
        ext z
        simp only [mem_setOf_eq, mem_inter_iff, mem_iInter, mem_union, mem_preimage,
          mem_singleton_iff]
      rw [e]
      refine (measurableSet_lt hf measurable_const).inter
        (MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ => ?_)
      exact ((hgm l) hn).union ((measurableSet_eq_fun (hr.comp (hgm l)) measurable_fst).inter
        (MeasurableSet.const _))
    · change ∀ᵐ x ∂d.law P i, _
      filter_upwards [ae_restrict_mem₀ ha, hfe, ae_all_iff.2 hge] with x hx hfx hgx
      have key : ∀ l, (g l (d.Z i x) = none ∨ (r (g l (d.Z i x)) = (d.Z i x).1 ∧ i ≤ l)) ↔
          (x ∈ d.active l → d.time i x < d.time l x ∨ (d.time i x = d.time l x ∧ i ≤ l)) := by
        intro l
        rw [hgx l]
        unfold InwardSurvey.earlier
        split_ifs with h
        · constructor
          · rintro (h1 | ⟨h1, h2⟩) _
            · exact absurd h1 (by simp)
            · exact Or.inr ⟨h1.symm, h2⟩
          · intro h1
            rcases h1 h.1 with h2 | ⟨h2, h3⟩
            · exact absurd h.2 (not_le.2 h2)
            · exact Or.inr ⟨h2.symm, h3⟩
        · exact ⟨fun _ hl => Or.inl (not_le.1 fun h' => h ⟨hl, h'⟩), fun _ => Or.inl rfl⟩
      change x ∈ E n i ↔ f (d.Z i x) < s ∧ ∀ l ≤ n, _
      rw [hfx]
      exact ⟨fun h => ⟨h.2.1, fun l hl => (key l).2 (h.2.2 l hl)⟩,
        fun h => ⟨hx, h.1, fun l hl => (key l).1 (h.2 l hl)⟩⟩
  · filter_upwards [hd.2.1] with x hx
    obtain ⟨k, hk, hkl⟩ := VisitLevels (d.e x) hx.1 d.labels hx.2 (s-2) (s-1) (by linarith)
    refine eventually_atTop.2 ⟨k, fun m hm => ?_⟩
    classical
    let S := (Finset.range (m+1)).filter (fun l => x ∈ d.active l)
    have hkS : k ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hm), hk⟩
    obtain ⟨l0, hl0, hmin⟩ := S.exists_min_image (fun l => d.time l x) ⟨k, hkS⟩
    let T := S.filter (fun l => d.time l x = d.time l0 x)
    have hT : T.Nonempty := ⟨l0, Finset.mem_filter.2 ⟨hl0, rfl⟩⟩
    obtain ⟨hlS, hlt⟩ := Finset.mem_filter.1 (T.min'_mem hT)
    obtain ⟨hlr, hla⟩ := Finset.mem_filter.1 hlS
    set l := T.min' hT with hl
    have hlm : l ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hlr)
    have htk : d.time l x ≤ d.time k x := hlt.le.trans (hmin k hkS)
    have hls : d.s l x < s := by
      have hmono : MonotoneOn (d.e x).A (d.e x).I := hx.1.1.2.2.2.2.2.1
      have h1 : d.s l x ≤ d.s k x := hmono hla.1.1 hk.1.1 htk
      have h2 : d.s k x < s-1 := hkl.2
      linarith
    have hE : x ∈ E m l := by
      refine ⟨hla, hls, fun l' hl' ha' => ?_⟩
      have hl'S : l' ∈ S := Finset.mem_filter.2
        ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hl'), ha'⟩
      have h1 : d.time l x ≤ d.time l' x := hlt.le.trans (hmin l' hl'S)
      rcases h1.lt_or_eq with h | h
      · exact Or.inl h
      · refine Or.inr ⟨h, ?_⟩
        rw [hl]
        exact T.min'_le l' (Finset.mem_filter.2 ⟨hl'S, h.symm.trans hlt⟩)
    refine ⟨l, ⟨hlm, hE⟩, fun l' h' => ?_⟩
    obtain ⟨hl'm, h'⟩ := h'
    rcases h'.2.2 l hlm hE.1 with a | ⟨a, b⟩
    · rcases hE.2.2 l' hl'm h'.1 with c | ⟨c, e⟩
      · exact absurd (a.trans c) (lt_irrefl _)
      · rw [c] at a
        exact absurd a (lt_irrefl _)
    · rcases hE.2.2 l' hl'm h'.1 with c | ⟨c, e⟩
      · rw [a] at c
        exact absurd c (lt_irrefl _)
      · exact le_antisymm b e

end IGBlueprint.Lib.N34_2
