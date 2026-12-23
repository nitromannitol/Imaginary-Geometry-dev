import IGBlueprint.Lib.N51_3FinEvn
import IGBlueprint.Lib.N51_3FinDefs

/-!
# Node 51.3: the position of a cell in the tour

`ps v P` is the supremum of the places of the events before the end of `P`. `place`: the tour is at the end of `P` at this time. `place_inj`: two
curves which grow along the branches have the same position only if they are equal.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N51_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N1_1 (Lc Lc_part Lc_nonneg part_part part_zero_one part_run)
open IGBlueprint.Lib.StrongMarkov (prefix_trans prefix_part prefix_self_part)

local notation "I" => unitInterval

variable {S : Set Sph} {B : Sph → Curve} {e : BoundaryList} {Z : Curve} {v : Curve → ℝ} {P Q : Curve}

/-- The events before the end of `P`. -/
def Bf (S : Set Sph) (B : Sph → Curve) (P : Curve) : Set Curve := {A | Evt S B A ∧ A.StrictPrefix P}

/-- The position. -/
def ps (S : Set Sph) (B : Sph → Curve) (v : Curve → ℝ) (P : Curve) : ℝ := sSup (v '' Bf S B P)

theorem Rd.position (h : Rd S B e Z v) (d : Fusion) : position (fun n => B (e n)) v d = ps S B v (Fusion.past d) := by
  unfold N51_3Fin.position ps Bf
  congr 2
  ext A
  exact and_congr_left fun _ => h.events

theorem Rd.bdd (h : Rd S B e Z v) (P : Curve) : BddAbove (v '' Bf S B P) := ⟨1, by rintro _ ⟨A, hA, rfl⟩; exact (h.val hA.1).1.2⟩

theorem Rd.le_ps (h : Rd S B e Z v) {A : Curve} (hA : A ∈ Bf S B P) : v A ≤ ps S B v P := le_csSup (h.bdd P) (mem_image_of_mem v hA)

theorem Grown.bf (hP : Grown S B P) (h : BTree S B) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) : ∃ u ∈ Ioo t 1, P.part 0 u ∈ Bf S B P := by
  obtain ⟨u, hu, hu'⟩ := hP.inner h ht
  have huI : u ∈ Ico (0:ℝ) 1 := ⟨ht.1.trans hu.1.le, hu.2⟩
  exact ⟨u, hu, hP.evt huI hu', N51_1Fin.Tre.strict_part hP.1 huI⟩

theorem Grown.ne (hP : Grown S B P) (h : BTree S B) : (v '' Bf S B P).Nonempty := by
  obtain ⟨u, -, hu⟩ := hP.bf h ⟨le_rfl, zero_lt_one⟩
  exact ⟨_, mem_image_of_mem v hu⟩

theorem Rd.ps_le (h : Rd S B e Z v) (hP : Grown S B P) {b : ℝ} (hb : ∀ A ∈ Bf S B P, v A ≤ b) : ps S B v P ≤ b :=
  csSup_le (hP.ne h.tree) (by rintro _ ⟨A, hA, rfl⟩; exact hb A hA)

/-- **The tour is at the end of the cut.** -/
theorem Rd.place (h : Rd S B e Z v) (hP : Grown S B P) : ps S B v P ∈ I ∧ Z.run (ps S B v P) = P.finish := by
  have hn : ∀ n : ℕ, ∃ u ∈ Ioo (1 - 1 / ((n:ℝ) + 2)) 1, P.part 0 u ∈ Bf S B P := fun n => by
    have h1 : 1 / ((n:ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    have h2 : 0 < 1 / ((n:ℝ) + 2) := by positivity
    exact hP.bf h.tree ⟨by linarith, by linarith⟩
  choose u hu hu' using hn
  have hu1 : Tendsto u atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds (fun n => (hu n).1.le) fun n => (hu n).2.le
    have h1 : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 2)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine this.congr fun n => ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
    simpa using tendsto_const_nhds.sub h1
  have huI : ∀ n, u n ∈ Ico (0:ℝ) 1 := fun n => ⟨by
    have h1 : 1 / ((n:ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    linarith [(hu n).1], (hu n).2⟩
  -- the places of these events converge to the supremum
  have hlim : Tendsto (fun n => v (P.part 0 (u n))) atTop (𝓝 (ps S B v P)) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun n => (h.le_ps (hu' n)).trans_lt ha⟩
    obtain ⟨_, ⟨A, hA, rfl⟩, hA'⟩ := exists_lt_of_lt_csSup (hP.ne h.tree) ha
    obtain ⟨t, ht, rfl⟩ := strict_piece hA.2
    filter_upwards [hu1.eventually (lt_mem_nhds ht.2)] with n hn
    exact hA'.trans (h.mono hA.1 (hu' n).1 (part_lt hP.1 ht.1 hn (huI n).2.le))
  have hmem : ps S B v P ∈ I := isClosed_Icc.mem_of_tendsto hlim (Eventually.of_forall fun n => (h.val (hu' n).1).1)
  refine ⟨hmem, ?_⟩
  have l1 := ((N17_2Window.continuous_run Z).tendsto (ps S B v P)).comp hlim
  have l2 := ((N17_2Window.continuous_run P).tendsto 1).comp hu1
  refine tendsto_nhds_unique l1 (l2.congr fun n => ?_)
  show P.run (u n) = Z.run (v (P.part 0 (u n)))
  rw [(h.val (hu' n).1).2, part_fin P ⟨(huI n).1, (huI n).2.le⟩]

/-- An event before the end of `P` is strictly before the position. -/
theorem Rd.lt_ps (h : Rd S B e Z v) (hP : Grown S B P) {A : Curve} (hA : A ∈ Bf S B P) : v A < ps S B v P := by
  obtain ⟨t, ht, rfl⟩ := strict_piece hA.2
  obtain ⟨u, hu, hu'⟩ := hP.bf h.tree ht
  exact (h.mono hA.1 hu'.1 (part_lt hP.1 ht.1 hu.1 hu.2.le)).trans_le (h.le_ps hu')

/-- Two grown curves: if `Q` ends before a proper beginning of `P`, its position is smaller. -/
theorem Rd.ps_lt (h : Rd S B e Z v) (hP : Grown S B P) (hQ : Grown S B Q) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) (hq : Q.Prefix (P.part 0 t)) :
    ps S B v Q < ps S B v P := by
  obtain ⟨u, hu, hu'⟩ := hP.bf h.tree ht
  refine (h.ps_le hQ fun A hA => ?_).trans_lt (h.lt_ps hP hu')
  refine (h.mono hA.1 hu'.1 ?_).le
  have h1 : (P.part 0 t).StrictPrefix (P.part 0 u) := part_lt hP.1 ht.1 hu.1 hu.2.le
  have hx := prefix_trans hA.2.1 hq
  refine ⟨prefix_trans hx h1.1, fun e' => h1.2 ?_⟩
  refine N51_1Fin.Tre.prefix_antisymm ?_ h1.1 (e' ▸ hx)
  have := len_le hq
  exact hQ.1.trans_le this

/-- **The position determines the curve.** -/
theorem Rd.place_inj (h : Rd S B e Z v) (hP : Grown S B P) (hQ : Grown S B Q) (heq : ps S B v P = ps S B v Q) : P = Q := by
  -- each proper beginning of `P` is a beginning of `Q`
  have key : ∀ {P Q : Curve}, Grown S B P → Grown S B Q → ps S B v P = ps S B v Q → P.Prefix Q := by
    intro P Q hP hQ heq
    refine N51_1Fin.Tre.prefix_of_strict hP.1 fun t ht => ?_
    by_contra hn
    -- an event of `P` after the time `t` is not a beginning of `Q`
    obtain ⟨u, hu, hA⟩ := hP.bf h.tree ht
    set A := P.part 0 u with hAdef
    have hAQ : ¬ A.Prefix Q := fun h' => hn (prefix_trans (part_lt hP.1 ht.1 hu.1 hu.2.le).1 h')
    by_cases hQA : ∀ C ∈ Bf S B Q, C.Prefix A
    · -- then `Q` is a beginning of `A`
      have : Q.Prefix A := N51_1Fin.Tre.prefix_of_strict hQ.1 fun s hs => by
        obtain ⟨r, hr, hr'⟩ := hQ.bf h.tree hs
        exact prefix_trans (part_lt hQ.1 hs.1 hr.1 hr.2.le).1 (hQA _ hr')
      exact (h.ps_lt hP hQ ⟨ht.1.trans hu.1.le, hu.2⟩ this).ne heq.symm
    · push Not at hQA
      obtain ⟨C, hC, hCA⟩ := hQA
      have hAC : ¬ A.Prefix C := fun h' => hAQ (prefix_trans h' hC.2.1)
      obtain ⟨s, hs, hCs⟩ := strict_piece hC.2
      have huI : u ∈ Ico (0:ℝ) 1 := ⟨ht.1.trans hu.1.le, hu.2⟩
      -- all continuations of `A` in `P` are on the same side of all continuations of `C` in `Q`
      have contP : ∀ {A' : Curve}, A' ∈ Bf S B P → A.Prefix A' → ∀ {C' : Curve}, C' ∈ Bf S B Q → C.Prefix C' → (v A < v C ↔ v A' < v C') := by
        intro A' hA' h1 C' hC' h2
        rw [h.conv hA.1 hA'.1 hC.1 h1 hAC]
        have hCA' : ¬ C.Prefix A' := fun h3 => by
          obtain ⟨a, ha, ea⟩ := strict_piece hA'.2
          rcases le_total u a with h4 | h4
          · obtain ⟨b, hb, eb⟩ := h3
            rw [ea, part_part P ⟨ha.1, ha.2.le⟩ hb] at eb
            have hba : a * b ∈ I := unitInterval.mul_mem ⟨ha.1, ha.2.le⟩ hb
            rcases le_total (a * b) u with h5 | h5
            · exact hCA (eb ▸ prefix_part hba ⟨huI.1, huI.2.le⟩ h5)
            · exact hAC (eb ▸ prefix_part ⟨huI.1, huI.2.le⟩ hba h5)
          · exact hCA (prefix_trans h3 (ea ▸ prefix_part ⟨ha.1, ha.2.le⟩ ⟨huI.1, huI.2.le⟩ h4))
        have h5 := h.conv hC.1 hC'.1 hA'.1 h2 hCA'
        have n1 : v A' ≠ v C := fun h6 => hCA' (by rw [h.inj hA'.1 hC.1 h6]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, part_zero_one _⟩)
        have n2 : v A' ≠ v C' := fun h6 => hCA' (by rw [h.inj hA'.1 hC'.1 h6]; exact h2)
        constructor
        · intro h6
          by_contra! h7
          exact lt_asymm h6 (h5.2 (lt_of_le_of_ne h7 n2.symm))
        · intro h6
          by_contra! h7
          exact lt_asymm h6 (h5.1 (lt_of_le_of_ne h7 n1.symm))
      -- the positions of `P` and `Q` are limits of continuations
      have late : ∀ {P : Curve}, Grown S B P → ∀ {A : Curve}, A ∈ Bf S B P → ∀ b, (∀ A' ∈ Bf S B P, A.Prefix A' → v A' ≤ b) → ps S B v P ≤ b := by
        intro P hP A hA b hb
        refine h.ps_le hP fun X hX => ?_
        obtain ⟨x, hx, rfl⟩ := strict_piece hX.2
        obtain ⟨a, ha, rfl⟩ := strict_piece hA.2
        rcases le_total x a with h1 | h1
        · refine le_trans ?_ (hb _ hA ⟨1, ⟨zero_le_one, le_rfl⟩, part_zero_one _⟩)
          rcases h1.lt_or_eq with h2 | rfl
          · exact (h.mono hX.1 hA.1 (part_lt hP.1 hx.1 h2 ha.2.le)).le
          · exact le_rfl
        · exact hb _ hX (prefix_part ⟨ha.1, ha.2.le⟩ ⟨hx.1, hx.2.le⟩ h1)
      have rA : A.Prefix A := ⟨1, ⟨zero_le_one, le_rfl⟩, part_zero_one _⟩
      have rC : C.Prefix C := ⟨1, ⟨zero_le_one, le_rfl⟩, part_zero_one _⟩
      by_cases hlt : v A < v C
      · have h1 : ps S B v P ≤ v C := late hP hA _ fun A' hA' h2 => ((contP hA' h2 hC rC).1 hlt).le
        exact absurd heq (h1.trans_lt (h.lt_ps hQ hC)).ne
      · have h1 : ps S B v Q ≤ v A := late hQ hC _ fun C' hC' h2 => not_lt.1 fun h3 => hlt ((contP hA rA hC' h2).2 h3)
        exact absurd heq (h1.trans_lt (h.lt_ps hP hA)).ne'
  exact N51_1Fin.Tre.prefix_antisymm hP.1 (key hP hQ heq) (key hQ hP heq.symm)

end IGBlueprint.Lib.N51_3Fin
