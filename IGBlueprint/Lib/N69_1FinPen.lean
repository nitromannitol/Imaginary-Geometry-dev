import IGBlueprint.Lib.N69_1FinSpl
import IGBlueprint.Lib.N60_4FinSuf
import IGBlueprint.Lib.N47_4FinTls

/-!
# Node 69.1: pending tests of a path, and the solution of the equation for the programs

`pendF` reads the pending tests of a function on a time interval; `pend_arc`: it is `pendingTests` of the curve; `pendF_add`: it can be read in two parts.
`Spl.solve`: there is an assignment of programs to the gaps such that each gap has the program which is pending at its start, along the path of this
assignment.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N69_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Clocked exists_clocked)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

local notation "I" => unitInterval

/-- The arc of a function on `[a, c]`. -/
def arcF (G : ℝ → Sph) (a c : ℝ) : Curve := Curve.ofFun fun s => G (a + (c - a) * s)

variable {D : HitBook} {G G' : ℝ → Sph} {a b c τ : ℝ}

theorem arcF_cont (hac : a ≤ c) (hG : ContinuousOn G (Icc a c)) : ContinuousOn (fun s => G (a + (c - a) * s)) I :=
  hG.comp (by fun_prop) fun _ hs => N47_2Fin.aff_mem hac hs

theorem arcF_part {κ : ℝ → ℝ} (hκ : Clocked (fun s => G (a + (c - a) * s)) κ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    (arcF G a c).part (κ u) (κ v) = arcF G (a + (c - a) * u) (a + (c - a) * v) := by
  have hs : Icc u v ⊆ I := Icc_subset_Icc hu hv
  have h := N47_2Fin.part_of (d := arcF G a c) (G := fun s => G (a + (c - a) * s)) (σ := κ) huv (hκ.cont.mono hs) (hκ.mono.mono hs)
    fun t ht => hκ.run t (hs ht)
  rw [h]
  unfold arcF
  congr 1; funext s; congr 1; ring

/-- The times of `[a, c]` at the test `i`. -/
def hitsF (D : HitBook) (G : ℝ → Sph) (a c : ℝ) (i : HitName) : Set ℝ := {t ∈ Icc a c | G t ∈ pt '' D.tests i}

/-- The pending tests of `G` on `[a, c]`. -/
def pendF (D : HitBook) (G : ℝ → Sph) (c : ℝ) : ℝ → List (ℝ × HitName) → List (ℝ × HitName)
  | _, [] => []
  | a, i::l => if (hitsF D G a c i.2).Nonempty then pendF D G c (sInf (hitsF D G a c i.2)) l else i::l

variable {i : ℝ × HitName} {l : List (ℝ × HitName)}

theorem least (hG : ContinuousOn G (Icc a c)) {j : HitName} (h : (hitsF D G a c j).Nonempty) : IsLeast (hitsF D G a c j) (sInf (hitsF D G a c j)) := by
  have hcl : IsClosed (hitsF D G a c j) := hG.preimage_isClosed_of_isClosed isClosed_Icc (N47_4Fin.isClosed_test D j)
  have hb : BddBelow (hitsF D G a c j) := ⟨a, fun x hx => hx.1.1⟩
  exact ⟨hcl.csInf_mem h hb, fun x hx => csInf_le hb hx⟩

theorem pendF_hit (h : IsLeast (hitsF D G a c i.2) τ) : pendF D G c a (i::l) = pendF D G c τ l := by
  show (if (hitsF D G a c i.2).Nonempty then pendF D G c (sInf (hitsF D G a c i.2)) l else i::l) = _
  rw [ite_eq_left ⟨τ, h.1⟩, h.csInf_eq]

theorem pendF_no (h : ∀ t ∈ Icc a c, G t ∉ pt '' D.tests i.2) : pendF D G c a (i::l) = i::l := by
  show (if (hitsF D G a c i.2).Nonempty then pendF D G c (sInf (hitsF D G a c i.2)) l else i::l) = _
  rw [ite_eq_right]; rintro ⟨t, ht⟩; exact h t ht.1 ht.2

/-- `pendF` is `pendingTests` of the curve. -/
theorem pend_arc (l : List (ℝ × HitName)) : ∀ {a : ℝ}, a ≤ c → ContinuousOn G (Icc a c) → pendingTests D l (arcF G a c) = pendF D G c a l := by
  induction l with
  | nil => intro a _ _; rfl
  | cons i l ih =>
    intro a hac hG
    obtain ⟨κ, hκ⟩ := exists_clocked (arcF_cont hac hG)
    have hr : ∀ u ∈ I, (arcF G a c).run (κ u) = G (a + (c - a) * u) := hκ.run
    set E := pt '' D.tests i.2 with eE
    show (if (arcF G a c).run ((arcF G a c).firstTime E) ∈ E then pendingTests D l ((arcF G a c).part ((arcF G a c).firstTime E) 1) else i::l) = _
    by_cases h : (hitsF D G a c i.2).Nonempty
    · have hl := least hG h
      set τ := sInf (hitsF D G a c i.2)
      obtain ⟨u, hu, hu', huw⟩ : ∃ u ∈ I, a + (c - a) * u = τ ∧ ∀ w ∈ I, τ ≤ a + (c - a) * w → u ≤ w := by
        rcases hac.eq_or_lt with h1 | h1
        · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [mul_zero, add_zero]; exact le_antisymm hl.1.1.1 (hl.1.1.2.trans h1.ge), fun w hw _ => hw.1⟩
        · have hd : 0 < c - a := by linarith
          refine ⟨(τ - a) / (c - a), ⟨div_nonneg (by linarith [hl.1.1.1]) hd.le, (div_le_one hd).2 (by linarith [hl.1.1.2])⟩, ?_, fun w _ h2 => ?_⟩
          · field_simp; ring
          · rw [div_le_iff₀ hd]; linarith
      have hE : (arcF G a c).run (κ u) ∈ E := by rw [hr u hu, hu']; exact hl.1.2
      have hκu := hκ.maps hu
      obtain ⟨f1, f2, f3, -⟩ := N47_4Fin.run_firstTime_mem (N47_4Fin.isClosed_test D i.2) hκu hE
      have hf : (arcF G a c).firstTime E = κ u := by
        refine le_antisymm f3 ?_
        obtain ⟨w, hw, e⟩ := hκ.surj f2
        rw [← e] at f1 ⊢
        rw [hr w hw] at f1
        exact hκ.mono hu hw (huw w hw (hl.2 ⟨N47_2Fin.aff_mem hac hw, f1⟩))
      rw [ite_eq_left f1, hf, pendF_hit hl]
      have h2 := arcF_part hκ hu.1 hu.2 le_rfl
      rw [hκ.one, hu', mul_one, add_sub_cancel] at h2
      rw [h2]
      exact ih hl.1.1.2 (hG.mono (Icc_subset_Icc_left hl.1.1.1))
    · have hno : ∀ t ∈ Icc a c, G t ∉ E := fun t ht h' => h ⟨t, ht, h'⟩
      rw [pendF_no hno, ite_eq_right]
      intro h'
      have hm : (arcF G a c).firstTime E ∈ I := N4_1.firstTime_mem _ _
      obtain ⟨w, hw, e⟩ := hκ.surj hm
      rw [← e, hr w hw] at h'
      exact hno _ (N47_2Fin.aff_mem hac hw) h'

theorem hits_mono (hbc : b ≤ c) {j : HitName} (h : IsLeast (hitsF D G a b j) τ) : IsLeast (hitsF D G a c j) τ :=
  ⟨⟨⟨h.1.1.1, h.1.1.2.trans hbc⟩, h.1.2⟩, fun x hx => by
    rcases le_total x b with h1 | h1
    · exact h.2 ⟨⟨hx.1.1, h1⟩, hx.2⟩
    · exact h.1.1.2.trans h1⟩

/-- **The pending tests in two parts.** -/
theorem pendF_add (hbc : b ≤ c) (l : List (ℝ × HitName)) : ∀ {a : ℝ}, a ≤ b → ContinuousOn G (Icc a b) →
    pendF D G c a l = pendF D G c b (pendF D G b a l) := by
  induction l with
  | nil => intro a _ _; rfl
  | cons i l ih =>
    intro a hab hG
    by_cases h : (hitsF D G a b i.2).Nonempty
    · have hl := least hG h
      rw [pendF_hit hl, pendF_hit (hits_mono hbc hl)]
      exact ih hl.1.1.2 (hG.mono (Icc_subset_Icc_left hl.1.1.1))
    · have hno : ∀ t ∈ Icc a b, G t ∉ pt '' D.tests i.2 := fun t ht h' => h ⟨t, ht, h'⟩
      rw [pendF_no hno]
      have e : hitsF D G a c i.2 = hitsF D G b c i.2 := by
        ext t
        exact ⟨fun ht => ⟨⟨not_lt.1 fun h' => hno t ⟨ht.1.1, h'.le⟩ ht.2, ht.1.2⟩, ht.2⟩, fun ht => ⟨⟨hab.trans ht.1.1, ht.1.2⟩, ht.2⟩⟩
      show (if (hitsF D G a c i.2).Nonempty then pendF D G c (sInf (hitsF D G a c i.2)) l else i::l) = _
      rw [e]; rfl

theorem hits_congr (h : EqOn G G' (Icc a c)) (j : HitName) : hitsF D G a c j = hitsF D G' a c j := by
  ext t; exact and_congr_right fun ht => by rw [h ht]

theorem pendF_congr (hG : ContinuousOn G (Icc a c)) (h : EqOn G G' (Icc a c)) (l : List (ℝ × HitName)) : pendF D G c a l = pendF D G' c a l := by
  induction l generalizing a with
  | nil => rfl
  | cons i l ih =>
    show (if (hitsF D G a c i.2).Nonempty then pendF D G c (sInf (hitsF D G a c i.2)) l else i::l) =
      if (hitsF D G' a c i.2).Nonempty then pendF D G' c (sInf (hitsF D G' a c i.2)) l else i::l
    rw [← hits_congr h]
    split_ifs with h1
    · have hs := Icc_subset_Icc_left (b := c) (least hG h1).1.1.1
      exact ih (hG.mono hs) (h.mono hs)
    · rfl

theorem pendF_suffix (l : List (ℝ × HitName)) : ∀ a : ℝ, pendF D G c a l <:+ l := by
  induction l with
  | nil => exact fun _ => List.suffix_rfl
  | cons i l ih =>
    intro a
    show (if (hitsF D G a c i.2).Nonempty then pendF D G c (sInf (hitsF D G a c i.2)) l else i::l) <:+ i::l
    split_ifs
    · exact (ih _).trans (List.suffix_cons i l)
    · exact List.suffix_rfl

theorem pool_suffix {l' : List (ℝ × HitName)} {o : Option ℝ} (h : (⟨l,o⟩ : HitProgram) ∈ Pool) (hs : l' <:+ l) : (⟨l',o⟩ : HitProgram) ∈ Pool := by
  obtain ⟨⟨-, h2⟩, h3⟩ := h
  refine ⟨⟨?_, fun θ hθ => h2 θ ?_⟩, h3⟩
  · obtain ⟨θ, hθ⟩ := Option.isSome_iff_exists.1 h3
    have : o = some θ := hθ
    subst this
    simp [HitProgram.letters]
  · unfold HitProgram.letters at hθ ⊢
    rcases List.mem_append.1 hθ with h | h
    · exact List.mem_append_left _ ((hs.map _).subset h)
    · exact List.mem_append_right _ h

variable {ι : Type*} {F : ℝ → Sph} {S : Set ι} {lo hi : ι → ℝ} {γ : ι → HitProgram → ℝ → Sph} {Φ : SphereMap}

/-- **The equation for the programs has a solution.** -/
theorem Spl.solve (H : Spl F S lo hi Pool γ) (hΦ : ∀ a : ι → HitProgram, (∀ C ∈ S, a C ∈ Pool) → ContinuousOn (Φ ∘ om F S lo hi γ a) (Icc 0 1)) (o : Option ℝ) :
    ∀ (n : ℕ) (l : List (ℝ × HitName)), l.length ≤ n → (⟨l,o⟩ : HitProgram) ∈ Pool → ∀ s ∈ Icc (0 : ℝ) 1, s ∈ Fr S lo hi →
      ∃ a : ι → HitProgram, (∀ C ∈ S, a C ∈ Pool) ∧ ∀ C ∈ S, s ≤ lo C → a C = ⟨pendF D (Φ ∘ om F S lo hi γ a) (lo C) s l,o⟩ := by
  intro n
  induction n with
  | zero =>
    intro l hl hp s _ _
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
    exact ⟨fun _ => ⟨[],o⟩, fun _ _ => hp, fun _ _ _ => rfl⟩
  | succ n ih =>
    intro l hl hp s hs hf
    match l, hl, hp with
    | [], _, hp => exact ⟨fun _ => ⟨[],o⟩, fun _ _ => hp, fun _ _ _ => rfl⟩
    | i::l, hl, hp =>
      set a₀ : ι → HitProgram := fun _ => ⟨i::l,o⟩
      have h₀ := hΦ a₀ fun _ _ => hp
      have hs1 : Icc s 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left hs.1
      by_cases h : (hitsF D (Φ ∘ om F S lo hi γ a₀) s 1 i.2).Nonempty
      · have hl1 := least (h₀.mono hs1) h
        set τ := sInf (hitsF D (Φ ∘ om F S lo hi γ a₀) s 1 i.2)
        obtain ⟨y, hy1, hy2, hy, hyl⟩ : ∃ y, τ ≤ y ∧ y ≤ 1 ∧ y ∈ Fr S lo hi ∧ ∀ C ∈ S, lo C < y → lo C < τ := by
          by_cases hτ : τ ∈ Fr S lo hi
          · exact ⟨τ, le_rfl, hl1.1.1.2, hτ, fun _ _ h => h⟩
          · unfold Fr at hτ; simp only [mem_ofPred_eq, not_forall, not_not] at hτ
            obtain ⟨C, hC, h1⟩ := hτ
            refine ⟨hi C, h1.2.le, H.hi C hC, H.free_e hC, fun B hB h2 => ?_⟩
            by_cases hE : B = C
            · rw [hE]; exact h1.1
            rcases H.disj B hB C hC hE with h3 | h3
            · linarith [H.lt B hB, h1.1]
            · linarith
        have hτ0 : 0 ≤ τ := hs.1.trans hl1.1.1.1
        have hsuf := pendF_suffix (D := D) (G := Φ ∘ om F S lo hi γ a₀) (c := y) l τ
        obtain ⟨a₁, h₁, h₁'⟩ := ih (pendF D (Φ ∘ om F S lo hi γ a₀) y τ l) (hsuf.length_le.trans (by simpa using hl))
          (pool_suffix hp (hsuf.trans (List.suffix_cons i l))) y ⟨hτ0.trans hy1, hy2⟩ hy
        set a : ι → HitProgram := fun C => if lo C < y then ⟨i::l,o⟩ else a₁ C
        have haP : ∀ C ∈ S, a C ∈ Pool := fun C hC => by
          show (if lo C < y then _ else _) ∈ Pool
          split_ifs
          exacts [hp, h₁ C hC]
        have e0 : ∀ t ≤ y, om F S lo hi γ a t = om F S lo hi γ a₀ t := fun t ht => H.om_eq (fun C _ h2 v _ => by
          show γ C (if lo C < y then _ else _) v = _
          rw [ite_eq_left h2]) ht
        have e1 : ∀ t, y ≤ t → om F S lo hi γ a t = om F S lo hi γ a₁ t := fun t ht => H.om_eq' hy (fun C _ h2 => by
          show (if lo C < y then _ else _) = _
          rw [ite_eq_right (not_lt.2 h2)]) ht
        have hac := hΦ a haP
        refine ⟨a, haP, fun C hC hsC => ?_⟩
        have hC1 : lo C ≤ 1 := (H.lt C hC).le.trans (H.hi C hC)
        by_cases h2 : lo C < y
        · have h3 := hyl C hC h2
          have h4 : a C = ⟨i::l,o⟩ := ite_eq_left h2
          rw [h4, pendF_no fun t ht h5 => ?_]
          refine absurd (hl1.2 ⟨⟨ht.1, ht.2.trans hC1⟩, ?_⟩) (not_le.2 (ht.2.trans_lt h3))
          show Φ (om F S lo hi γ a₀ t) ∈ _
          rw [← e0 t (ht.2.trans h2.le)]; exact h5
        · have h2' := not_lt.1 h2
          have h4 : a C = a₁ C := ite_eq_right h2
          have hle : IsLeast (hitsF D (Φ ∘ om F S lo hi γ a) s (lo C) i.2) τ := by
            refine ⟨⟨⟨hl1.1.1.1, hy1.trans h2'⟩, ?_⟩, fun t ht => ?_⟩
            · show Φ (om F S lo hi γ a τ) ∈ _
              rw [e0 τ hy1]; exact hl1.1.2
            · by_contra h5
              refine h5 (hl1.2 ⟨⟨ht.1.1, ht.1.2.trans hC1⟩, ?_⟩)
              show Φ (om F S lo hi γ a₀ t) ∈ _
              rw [← e0 t ((not_le.1 h5).le.trans hy1)]; exact ht.2
          have c1 : ContinuousOn (Φ ∘ om F S lo hi γ a) (Icc τ y) := hac.mono (Icc_subset_Icc hτ0 hy2)
          have c2 : ContinuousOn (Φ ∘ om F S lo hi γ a) (Icc y (lo C)) := hac.mono (Icc_subset_Icc (hτ0.trans hy1) hC1)
          rw [h4, h₁' C hC h2', pendF_hit hle, pendF_add h2' l hy1 c1,
            pendF_congr c1 (G' := Φ ∘ om F S lo hi γ a₀) (fun t ht => congrArg Φ (e0 t ht.2)),
            pendF_congr c2 (G' := Φ ∘ om F S lo hi γ a₁) (fun t ht => congrArg Φ (e1 t ht.1))]
      · refine ⟨a₀, fun _ _ => hp, fun C hC hsC => ?_⟩
        rw [pendF_no fun t ht h1 => h ⟨t, ⟨ht.1, ht.2.trans ((H.lt C hC).le.trans (H.hi C hC))⟩, h1⟩]

end IGBlueprint.Lib.N69_1Fin
