import IGBlueprint.Lib.N36_3Defs
import IGBlueprint.Lib.StrongMarkovPrefix
import IGBlueprint.Lib.N1_1Lift
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.CurveBorel

/-!
# Node 36.3: the order of prefixes and the uniqueness of a completion

A nontrivial curve all of whose strict prefixes are prefixes of another curve is itself a prefix
of it, so the completion of an excursion is unique (`completion_unique`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N36_3

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N1_1 IGBlueprint.Lib.CurveMeas
open IGBlueprint.Lib.CurveRepMeasurable IGBlueprint.Lib.CurveBorel

local notation "I" => unitInterval

theorem Lc_pos_of_nontrivial {c : Curve} (h : c.Nontrivial) : 0 < Lc c := by
  rcases (Lc_nonneg c).lt_or_eq with hL | hL
  · exact hL
  · exfalso
    obtain ⟨x, ⟨s, hs, rfl⟩, y, ⟨t, ht, rfl⟩, hne⟩ := h
    apply hne
    rw [N1_2.run_eq_rep c ⟨s, hs⟩, N1_2.run_eq_rep c ⟨t, ht⟩,
      const_of_cs (rep_mem c) hL.symm ⟨s, hs⟩, const_of_cs (rep_mem c) hL.symm ⟨t, ht⟩]

theorem continuous_part0 (c : Curve) : Continuous fun x : ℝ => c.part 0 x := by
  have e : (fun x : ℝ => c.part 0 x) =
      fun x => Curve.ofRaw (partOf c.rep 0 x) := funext fun x => part_eq_partOf c 0 x
  rw [e]
  exact continuous_ofRaw.comp (continuous_partOf.comp
    (continuous_const.prodMk (continuous_const.prodMk continuous_id)))

theorem Lc_le_of_prefix {a b : Curve} (h : a.Prefix b) : Lc a ≤ Lc b := by
  obtain ⟨t, ht, rfl⟩ := h
  rw [Lc_part b ht]
  exact mul_le_of_le_one_left (Lc_nonneg b) ht.2

/-- A curve whose strict prefixes are all prefixes of `d` is a prefix of `d`. -/
theorem prefix_of_strict {c d : Curve} (hc : c.Nontrivial)
    (h : ∀ p, Curve.StrictPrefix p c → p.Prefix d) : c.Prefix d := by
  have hL : 0 < Lc c := Lc_pos_of_nontrivial hc
  have key : ∀ x ∈ Ico (0 : ℝ) 1,
      x * Lc c / Lc d ∈ I ∧ d.part 0 (x * Lc c / Lc d) = c.part 0 x := by
    intro x hx
    have hxI : x ∈ I := ⟨hx.1, hx.2.le⟩
    have hs : Curve.StrictPrefix (c.part 0 x) c := by
      refine ⟨StrongMarkov.prefix_self_part hxI, fun e => ?_⟩
      have := congrArg Lc e
      rw [Lc_part c hxI] at this
      exact hx.2.ne (mul_right_cancel₀ hL.ne' (this.trans (one_mul _).symm))
    obtain ⟨y, hy, e⟩ := h _ hs
    have hLe := congrArg Lc e
    rw [Lc_part d hy, Lc_part c hxI] at hLe
    by_cases hd : Lc d = 0
    · have hx0 : x = 0 := by
        rw [hd, mul_zero] at hLe
        exact (mul_eq_zero.1 hLe.symm).resolve_right hL.ne'
      subst hx0
      rw [zero_mul, zero_div]
      refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
      have hy0 : (c.part 0 0).Prefix d := h _ hs
      obtain ⟨t, ht, e'⟩ := hy0
      rw [← e']
      have h2 := congrArg (fun q : Curve => q.part 0 0) e'
      rw [N1_1.part_part d ht ⟨le_rfl, zero_le_one⟩, mul_zero,
        N1_1.part_part c ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩, mul_zero] at h2
      rw [e', h2]
    · have hy' : x * Lc c / Lc d = y := by
        rw [← hLe, mul_div_assoc, div_self hd, mul_one]
      rw [hy']
      exact ⟨hy, e⟩
  have h1 : (1 : ℝ) ∈ closure (Ico (0 : ℝ) 1) := by
    rw [closure_Ico zero_ne_one]
    exact right_mem_Icc.2 zero_le_one
  have hmem : (1 : ℝ) * Lc c / Lc d ∈ I := by
    have hcont : Continuous fun x : ℝ => x * Lc c / Lc d :=
      (continuous_id.mul continuous_const).div_const _
    have hcl : IsClosed (I : Set ℝ) := isClosed_Icc
    exact hcl.closure_subset (map_mem_closure (f := fun x : ℝ => x * Lc c / Lc d) hcont h1
      fun x hx => (key x hx).1)
  refine ⟨_, hmem, ?_⟩
  have heq : EqOn (fun x : ℝ => d.part 0 (x * Lc c / Lc d)) (fun x => c.part 0 x) (Ico 0 1) :=
    fun x hx => (key x hx).2
  have := heq.closure ((continuous_part0 d).comp
    ((continuous_id.mul continuous_const).div_const _)) (continuous_part0 c) h1
  exact this.trans (StrongMarkov.part_zero_one' c)

theorem eq_of_prefix_prefix {c d : Curve} (hc : c.Nontrivial) (h : c.Prefix d)
    (h' : d.Prefix c) : c = d := by
  have hL : 0 < Lc c := Lc_pos_of_nontrivial hc
  have e : Lc c = Lc d := le_antisymm (Lc_le_of_prefix h) (Lc_le_of_prefix h')
  obtain ⟨t, ht, rfl⟩ := h
  have := Lc_part d ht
  rw [e] at this
  have ht1 : t = 1 :=
    mul_right_cancel₀ (e ▸ hL).ne' (this.symm.trans (one_mul _).symm)
  rw [ht1, StrongMarkov.part_zero_one']

theorem completion_unique (K : ℝ) (w : Word) (i : ℕ) (z : SeedList) (h : HField)
    (a : Excursion) (l l' : Curve)
    (hl : completesAt K w i z h a l) (hl' : completesAt K w i z h a l') : l = l' := by
  have key : ∀ c d : Curve, completesAt K w i z h a c → completesAt K w i z h a d →
      c.Prefix d := by
    intro c d hc hd
    refine prefix_of_strict hc.2.1 fun p hp => ?_
    obtain ⟨b, hb, hs, hpb⟩ := hc.2.2.2 p hp
    exact StrongMarkov.prefix_trans hpb (hd.2.2.1 b hb hs)
  exact eq_of_prefix_prefix hl.2.1 (key l l' hl hl') (key l' l hl' hl)

/-! ### A completion stays in the closed half plane -/

theorem trace_prefix_subset {a b : Curve} (h : a.Prefix b) : a.trace ⊆ b.trace := by
  obtain ⟨t, ht, rfl⟩ := h
  rw [N15_1.trace_part b le_rfl ht.1 ht.2]
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨s, ⟨hs.1, hs.2.trans ht.2⟩, rfl⟩

theorem trace_subset_of_strict {c : Curve} {S : Set Sph} (hS : IsClosed S) (hc : c.Nontrivial)
    (h : ∀ p, Curve.StrictPrefix p c → p.trace ⊆ S) : c.trace ⊆ S := by
  have hL : 0 < Lc c := Lc_pos_of_nontrivial hc
  have key : ∀ x ∈ Ico (0 : ℝ) 1, c.run x ∈ S := by
    intro x hx
    have hxI : x ∈ I := ⟨hx.1, hx.2.le⟩
    have hs : Curve.StrictPrefix (c.part 0 x) c := by
      refine ⟨StrongMarkov.prefix_self_part hxI, fun e => ?_⟩
      have := congrArg Lc e
      rw [Lc_part c hxI] at this
      exact hx.2.ne (mul_right_cancel₀ hL.ne' (this.trans (one_mul _).symm))
    refine h _ hs ?_
    rw [N15_1.trace_part c le_rfl hx.1 hx.2.le]
    exact ⟨x, ⟨hx.1, le_rfl⟩, rfl⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx' : x ∈ closure (Ico (0 : ℝ) 1) := by
    rw [closure_Ico zero_ne_one]
    exact hx
  have hcont : ContinuousOn c.run (closure (Ico (0 : ℝ) 1)) := by
    rw [closure_Ico zero_ne_one]
    exact N1_2.continuousOn_run c
  have := hcont.image_closure (mem_image_of_mem c.run hx')
  exact hS.closure_subset_iff.2 (image_subset_iff.2 key) this

/-- Prefixes of one curve `c`, one of them nontrivial, have a least common extension inside `c`.
It meets both prefix conditions of a completion; only closedness is left. -/
theorem sup_prefix (c : Curve) (S : Set Curve) (hS : ∀ p ∈ S, p.Prefix c)
    (hn : ∃ p ∈ S, p.Nontrivial) :
    ∃ l : Curve, l.Prefix c ∧ l.Nontrivial ∧ (∀ p ∈ S, p.Prefix l) ∧
      ∀ q, Curve.StrictPrefix q l → ∃ p ∈ S, q.Prefix p := by
  set T := {t : ℝ | t ∈ I ∧ c.part 0 t ∈ S} with hT
  have hmem : ∀ p ∈ S, ∃ t ∈ T, p = c.part 0 t := by
    intro p hp
    obtain ⟨t, ht, e⟩ := hS p hp
    exact ⟨t, ⟨ht, e.symm ▸ hp⟩, e.symm⟩
  have hbdd : BddAbove T := ⟨1, fun t ht => ht.1.2⟩
  obtain ⟨p0, hp0, hn0⟩ := hn
  obtain ⟨t0, ht0, e0⟩ := hmem p0 hp0
  have hsI : sSup T ∈ I :=
    ⟨ht0.1.1.trans (le_csSup hbdd ht0), csSup_le ⟨t0, ht0⟩ fun t ht => ht.1.2⟩
  set s := sSup T with hs
  have hLc : 0 < Lc c := by
    have h1 := Lc_pos_of_nontrivial hn0
    rw [e0, Lc_part c ht0.1] at h1
    exact pos_of_mul_pos_right h1 ht0.1.1
  have hspos : 0 < s := by
    have h1 := Lc_pos_of_nontrivial hn0
    rw [e0, Lc_part c ht0.1] at h1
    exact (pos_of_mul_pos_left h1 hLc.le).trans_le (le_csSup hbdd ht0)
  have hcut : ∀ a b : ℝ, b ∈ I → 0 ≤ a → a ≤ b → (c.part 0 a).Prefix (c.part 0 b) := by
    intro a b hb ha hab
    rcases hb.1.lt_or_eq with h0 | h0
    · have hu : a / b ∈ I := ⟨div_nonneg ha hb.1, (div_le_one h0).2 hab⟩
      refine ⟨a / b, hu, ?_⟩
      rw [N1_1.part_part c hb hu, mul_div_cancel₀ _ h0.ne']
    · have : a = b := le_antisymm hab (h0 ▸ ha)
      subst this
      exact ⟨1, ⟨zero_le_one, le_rfl⟩, StrongMarkov.part_zero_one' _⟩
  have hsub : ∀ p ∈ S, p.Prefix (c.part 0 s) := by
    intro p hp
    obtain ⟨t, ht, rfl⟩ := hmem p hp
    exact hcut t s hsI ht.1.1 (le_csSup hbdd ht)
  refine ⟨c.part 0 s, ⟨s, hsI, rfl⟩, hn0.mono (trace_prefix_subset (hsub p0 hp0)), hsub,
    fun q hq => ?_⟩
  obtain ⟨⟨u, hu, e⟩, hne⟩ := hq
  rw [N1_1.part_part c hsI hu] at e
  have hu1 : u < 1 := by
    refine hu.2.lt_of_ne fun h => hne ?_
    rw [← e, h, mul_one]
  have hlt : s * u < s := mul_lt_of_lt_one_right hspos hu1
  obtain ⟨t, ht, hut⟩ := exists_lt_of_lt_csSup ⟨t0, ht0⟩ hlt
  refine ⟨_, ht.2, ?_⟩
  rw [← e]
  exact hcut (s * u) t ht.1 (mul_nonneg hsI.1 hu.1) hut.le

end IGBlueprint.Lib.N36_3
