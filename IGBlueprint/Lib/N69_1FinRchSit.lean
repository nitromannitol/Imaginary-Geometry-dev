import IGBlueprint.Lib.N69_1FinRchDef
import IGBlueprint.Lib.N69_1FinGeo
import IGBlueprint.Lib.N69_1FinRea

/-!
# Node 69.1 for any alphabet: the lift from the target with its gaps before the interior contacts

As `N69_1FinPen` (`spl_solve`), `N69_1FinGap` and `N69_1FinGeo` (`Site`), for the programs of an alphabet; the proofs are the same.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N69_1Rch

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N60_4Fin (Bk ft ft_mem ft_inj run_cont)
open IGBlueprint.Lib.N47_2Fin (run_mem first_run disk_ne contact_on)
open IGBlueprint.Lib.N69_1Fin (Spl om Fr om_free pendF pendF_no pendF_hit pendF_add pendF_congr pendF_suffix hitsF least tr_map Gaps gaps_disk ord_bk ord_once ord_gap before_iff ord_disj back back_ft flip_mem gLo gHi back_image free_contact contact_free sep_gap gam near_time off_gap)

local notation "I" => unitInterval

theorem pool_suffix {A : Set ℝ} {l l' : List (ℝ × HitName)} {o : Option ℝ} (h : (⟨l,o⟩ : HitProgram) ∈ (Pool A)) (hs : l' <:+ l) : (⟨l',o⟩ : HitProgram) ∈ (Pool A) := by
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

variable {A : Set ℝ} {D : HitBook} {ι : Type*} {F : ℝ → Sph} {S : Set ι} {lo hi : ι → ℝ} {γ : ι → HitProgram → ℝ → Sph} {Φ : SphereMap}

/-- **The equation for the programs has a solution.** -/
theorem spl_solve (H : N69_1Fin.Spl F S lo hi (Pool A) γ) (hΦ : ∀ a : ι → HitProgram, (∀ C ∈ S, a C ∈ (Pool A)) → ContinuousOn (Φ ∘ om F S lo hi γ a) (Icc 0 1)) (o : Option ℝ) :
    ∀ (n : ℕ) (l : List (ℝ × HitName)), l.length ≤ n → (⟨l,o⟩ : HitProgram) ∈ (Pool A) → ∀ s ∈ Icc (0 : ℝ) 1, s ∈ Fr S lo hi →
      ∃ a : ι → HitProgram, (∀ C ∈ S, a C ∈ (Pool A)) ∧ ∀ C ∈ S, s ≤ lo C → a C = ⟨pendF D (Φ ∘ om F S lo hi γ a) (lo C) s l,o⟩ := by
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
        have haP : ∀ C ∈ S, a C ∈ (Pool A) := fun C hC => by
          show (if lo C < y then _ else _) ∈ (Pool A)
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

/-- What is used at one field. -/
structure Site (A : Set ℝ) (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (Q : HField → Prop) (g : HField) (d : Chamber → RoundCell) : Prop where
  shape : properShape K w u g (geometricBanks K w u g)
  cell : ∀ C ∈ Gaps (geometricBanks K w u g), Cell A D K w u Q g C (d C)

namespace Site

variable {A : Set ℝ} {D : HitBook} {K : ℝ} {w : Word} {u : ℂ} {Q : HField → Prop} {g : HField} {d : Chamber → RoundCell} (H : Site A D K w u Q g d)
  {C : Chamber} {p : HitProgram} {x : Sph}
include H

theorem encl : (geometricBanks K w u g).encloses (fullLift K w u g) := H.shape.2.2.2.2.1

theorem ord : (geometricBanks K w u g).ordered (fullLift K w u g) := H.encl.1

theorem strip (hC : C ∈ Gaps (geometricBanks K w u g)) : StripChart (d C).f C.U C.leave C.enter := (H.cell C hC).valid.1.1

theorem way_half (hC : C ∈ Gaps (geometricBanks K w u g)) (hp : p ∈ (Pool A)) :
    (wayG D K (coverDisk u ∘ (d C).f) p ((d C).coverField K u g)).trace ⊆ closure half :=
  ((H.cell C hC).good.chord p hp).trans (H.cell C hC).good.half

/-- The chord of the gap is the piece of the lift. -/
theorem chord_piece (hC : C ∈ Gaps (geometricBanks K w u g)) : (d C).f '' (chordG K ((d C).coverField K u g)).trace =
    (fullLift K w u g).run '' Icc (ft (fullLift K w u g) C.enter) (ft (fullLift K w u g) C.leave) := by
  have hD := gaps_disk hC
  have hb := ord_bk H.ord
  have h1 := (H.cell C hC).draws
  have h2 := (H.cell C hC).good.half
  have hdb := (H.cell C hC).data
  have hlt := (hb.lt hD).le
  rw [← N47_2Fin.trace_between ⟨hb.sub hD.1.1, hb.sub hD.2.1.1, hlt⟩]
  have h3 : (fullLift K w u g).between C.enter C.leave = (jointGraph ((K,(d C).b.innerWord K),(d C).coverField K u g)).map ((d C).f ∘ exchange) := h1
  rw [h3, hdb]
  have hx : ∀ Y : Curve, (Y.map exchange).trace = exchange '' Y.trace := fun Y => tr_map N17_2Rev.continuous_exchange.continuousOn
  unfold chordG at h2 ⊢
  rw [hx] at h2 ⊢
  rw [tr_map ((H.strip hC).1.1.2.comp N17_2Rev.continuous_exchange.continuousOn fun y hy => h2 (mem_image_of_mem _ hy)), image_comp]

theorem spl : Spl (back (fullLift K w u g)) (Gaps (geometricBanks K w u g)) (gLo (fullLift K w u g)) (gHi (fullLift K w u g)) (Pool A) (gam D K u g d) := by
  have hb := ord_bk H.ord
  refine ⟨(N60_4Fin.run_cont _).comp (by fun_prop), fun C _ => sub_nonneg.2 (ft_mem _ _).2, fun C hC => ?_, fun C _ => sub_le_self _ (ft_mem _ _).1,
    fun C hC D hD hne => ?_, fun C _ p _ => (N60_4Fin.run_cont _).continuousOn, fun C hC p hp => ?_, fun C hC p hp => ?_, fun C hC p hp => ?_⟩
  · exact sub_lt_sub_left (hb.lt (gaps_disk hC)) _
  · rcases ord_disj H.ord (gaps_disk hC) (gaps_disk hD) hne with h | h
    · exact Or.inr (sub_le_sub_left h _)
    · exact Or.inl (sub_le_sub_left h _)
  · have h1 := (N7_3Fin.map_facts (H.way_half hC hp) (H.strip hC).1.1.2).1
    unfold gLo; rw [back_ft (hb.sub (gaps_disk hC).2.1.1)]
    refine h1.trans ?_
    rw [(H.cell C hC).good.start p hp]; exact (H.strip hC).1.2.1
  · have h1 := (N7_3Fin.map_facts (H.way_half hC hp) (H.strip hC).1.1.2).2.1
    unfold gHi; rw [back_ft (hb.sub (gaps_disk hC).1.1)]
    refine h1.trans ?_
    rw [(H.cell C hC).good.finish p hp]; exact (H.strip hC).1.2.2
  · have h1 := (N7_3Fin.map_facts (H.way_half hC hp) (H.strip hC).1.1.2).2.2
    unfold gLo gHi; rw [back_image, ← H.chord_piece hC]
    show ((wayG D K (coverDisk u ∘ (d C).f) p ((d C).coverField K u g)).map (d C).f).trace ⊆ _
    rw [h1]; exact image_mono ((H.cell C hC).good.chord p hp)

/-- **The new path is simple up to a common interior contact.** -/
theorem inj {a : Chamber → HitProgram} (ha : ∀ C ∈ Gaps (geometricBanks K w u g), a C ∈ (Pool A)) (hx : x ∈ commonInterior (geometricBanks K w u g)) :
    InjOn (om (back (fullLift K w u g)) (Gaps (geometricBanks K w u g)) (gLo (fullLift K w u g)) (gHi (fullLift K w u g)) (gam D K u g d) a)
      (Icc 0 (1 - ft (fullLift K w u g) x)) := by
  refine H.spl.om_inj ha (sub_le_self _ (ft_mem _ _).1) (free_contact H.ord hx.1.1) (fun s hs hf r hr e => ?_) (fun C hC p hp => ?_)
    fun C hC B hB hne _ _ r hr he => ?_
  · have h1 := contact_free H.ord hx hs hf
    have hs' : 1 - s ∈ I := ⟨by linarith [hs.2, (ft_mem (fullLift K w u g) x).1], by linarith [hs.1]⟩
    have h2 := ord_once H.ord h1 hs' rfl
    have h3 := ord_once H.ord h1 (flip_mem hr) e
    linarith
  · exact N59_2Fin.simple_map' isClosed_closure.isCompact ((H.cell C hC).good.simple p hp) (H.way_half hC hp) (H.strip hC).1.1.2 (H.strip hC).2
  · unfold gLo gHi at hr he ⊢
    rw [back_image] at he
    rcases sep_gap H.ord (gaps_disk hC) (gaps_disk hB) hne (t := 1 - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩ he with h | h
    · right; congr 1; linarith
    · left; congr 1; linarith

/-- The new path stays on the lift. -/
theorem on_lift {a : Chamber → HitProgram} (ha : ∀ C ∈ Gaps (geometricBanks K w u g), a C ∈ (Pool A)) {s r t : ℝ}
    (hs' : s ∈ Fr (Gaps (geometricBanks K w u g)) (gLo (fullLift K w u g)) (gHi (fullLift K w u g)))
    (hr' : r ∈ Fr (Gaps (geometricBanks K w u g)) (gLo (fullLift K w u g)) (gHi (fullLift K w u g))) (ht : t ∈ Icc s r) :
    om (back (fullLift K w u g)) (Gaps (geometricBanks K w u g)) (gLo (fullLift K w u g)) (gHi (fullLift K w u g)) (gam D K u g d) a t ∈
      (fullLift K w u g).run '' Icc (1 - r) (1 - s) := by
  have h := H.spl.om_between ha hs' hr' ht
  rwa [← back_image, sub_sub_cancel, sub_sub_cancel]

theorem free0 : (0 : ℝ) ∈ Fr (Gaps (geometricBanks K w u g)) (gLo (fullLift K w u g)) (gHi (fullLift K w u g)) :=
  fun C hC h => absurd h.1 (not_lt.2 (H.spl.lo C hC))

theorem free1 : (1 : ℝ) ∈ Fr (Gaps (geometricBanks K w u g)) (gLo (fullLift K w u g)) (gHi (fullLift K w u g)) :=
  fun C hC h => absurd h.2 (not_lt.2 (H.spl.hi C hC))

theorem lift_closed : (fullLift K w u g).trace ⊆ (geometricBanks K w u g).closed := by
  rw [H.encl.2.1]; exact fun _ hz h => connectedComponentIn_subset _ _ h hz

theorem in_closed {a : Chamber → HitProgram} (ha : ∀ C ∈ Gaps (geometricBanks K w u g), a C ∈ (Pool A)) {t : ℝ} (ht : t ∈ I) :
    om (back (fullLift K w u g)) (Gaps (geometricBanks K w u g)) (gLo (fullLift K w u g)) (gHi (fullLift K w u g)) (gam D K u g d) a t ∈
      (fullLift K w u g).trace := by
  have h := H.on_lift ha H.free0 H.free1 ht
  rwa [sub_self, sub_zero] at h

theorem cov_cont {a : Chamber → HitProgram} (ha : ∀ C ∈ Gaps (geometricBanks K w u g), a C ∈ (Pool A)) : ContinuousOn
    (coverDisk u ∘ om (back (fullLift K w u g)) (Gaps (geometricBanks K w u g)) (gLo (fullLift K w u g)) (gHi (fullLift K w u g)) (gam D K u g d) a)
      (Icc 0 1) :=
  H.shape.2.2.2.2.2.1.comp (H.spl.om_cont ha).continuousOn fun _ ht => H.lift_closed (H.in_closed ha ht)

end Site

namespace Site

variable {A : Set ℝ} {D : HitBook} {K : ℝ} {w : Word} {u : ℂ} {Q : HField → Prop} {g : HField} {d : Chamber → RoundCell} (H : Site A D K w u Q g d)
  {C : Chamber} {p : HitProgram} {x : Sph} {a : Chamber → HitProgram}
include H

/-- The path with the assignment `a`. -/
abbrev pth (_ : Site A D K w u Q g d) (a : Chamber → HitProgram) : ℝ → Sph :=
  om (back (fullLift K w u g)) (Gaps (geometricBanks K w u g)) (gLo (fullLift K w u g)) (gHi (fullLift K w u g)) (gam D K u g d) a

theorem finish0 : (fullLift K w u g).finish = pt 0 := H.shape.2.1

theorem pth_zero : H.pth a 0 = pt 0 := by
  show om _ _ _ _ _ _ _ = _
  rw [om_free H.free0]; unfold back; rw [sub_zero]; exact H.finish0

theorem pth_contact {z : Sph} (hz : z ∈ (geometricBanks K w u g).contacts) : H.pth a (1 - ft (fullLift K w u g) z) = z := by
  show om _ _ _ _ _ _ _ = _
  rw [om_free (free_contact H.ord hz)]; exact back_ft ((ord_bk H.ord).sub hz.1)

/-- **Before the start of a gap the path avoids its image in the disk.** -/
theorem fresh_off (ha : ∀ C ∈ Gaps (geometricBanks K w u g), a C ∈ (Pool A)) (hC : C ∈ Gaps (geometricBanks K w u g)) {t : ℝ}
    (ht : t ∈ Icc 0 (gLo (fullLift K w u g) C)) : coverDisk u (H.pth a t) ∉ (coverDisk u ∘ (d C).f) '' half := by
  have hD := gaps_disk hC
  obtain ⟨r, hr, e⟩ := H.on_lift ha H.free0 (H.spl.free_l hC) ht
  have hr1 : ft (fullLift K w u g) C.leave ≤ r := by have := hr.1; unfold gLo at this; linarith
  have hrI : r ∈ I := ⟨(ft_mem _ _).1.trans hr1, by linarith [hr.2]⟩
  have hU := off_gap H.ord hD hrI hr1
  have hU' : (d C).f '' half = C.U := (H.strip hC).1.1.1.2.2.1.image_eq
  rw [image_comp, hU']
  show coverDisk u (om _ _ _ _ _ _ _) ∉ _
  rw [← e]
  rintro ⟨y, hy, he⟩
  obtain ⟨-, -, h3, h4, -⟩ := H.shape.2.2.2.2
  have hyo : y ∈ (geometricBanks K w u g).occupied := mem_iUnion₂.2 ⟨C, hD, hy⟩
  rcases H.lift_closed (run_mem _ hrI) with h1 | h1
  · exact hU (h3 hyo h1 he ▸ hy)
  · obtain ⟨z, -, hz⟩ := h4 C hD
    have h5 : coverDisk u y ∈ coverDisk u '' C.U := mem_image_of_mem _ hy
    rw [hz] at h5
    exact (connectedComponentIn_subset _ _ h5).2 ⟨_, h1, he.symm⟩

/-- **There are contacts arbitrarily near the target.** -/
theorem small {δ : ℝ} (hδ : 0 < δ) : ∃ z ∈ (geometricBanks K w u g).contacts, 0 < 1 - ft (fullLift K w u g) z ∧ 1 - ft (fullLift K w u g) z < δ := by
  have hb := ord_bk H.ord
  have h1 : ∀ t ∈ I, (fullLift K w u g).run t = pt 0 → t = 1 := fun t ht e => by
    have : t ∈ (fullLift K w u g).times (pt 0) := ⟨ht, e⟩
    rwa [H.shape.2.2.1] at this
  obtain ⟨U, hU, h2⟩ := near_time h1 hδ
  have h0 : (geometricBanks K w u g .left).run 0 = pt 0 := (H.ord.1 .left).2.1.trans H.finish0
  have h3 : ∀ᶠ t in 𝓝 (0 : ℝ), (geometricBanks K w u g .left).run t ∈ U := (run_cont _).continuousAt (by rw [h0]; exact hU)
  obtain ⟨η, hη, h4⟩ := Metric.eventually_nhds_iff.1 h3
  obtain ⟨z, ⟨v, hv, rfl⟩, hz⟩ := H.shape.2.2.2.2.2.2.2.2.2.2 (min (η / 2) (1 / 2)) ⟨by positivity, (min_le_right _ _).trans_lt (by norm_num)⟩
  have hv1 : v < η / 2 := hv.2.trans_le (min_le_left _ _)
  have hv2 : v < 1 / 2 := hv.2.trans_le (min_le_right _ _)
  have h5 := h4 (y := v) (by rw [Real.dist_eq, sub_zero, abs_of_pos hv.1]; linarith)
  have hzt := hb.sub hz.1
  have h6 := h2 _ (ft_mem _ _) (by rw [first_run hzt]; exact h5)
  have h7 : ft (fullLift K w u g) ((geometricBanks K w u g .left).run v) < 1 := (ft_mem _ _).2.lt_of_ne fun e => by
    have h8 := first_run hzt
    rw [show (fullLift K w u g).firstTime {(geometricBanks K w u g .left).run v} = 1 from e] at h8
    have h9 : (geometricBanks K w u g .left).run v = (geometricBanks K w u g .left).run 0 := by rw [h0, ← h8]; exact H.finish0
    exact hv.1.ne' (hb.simple .left ⟨hv.1.le, by linarith⟩ ⟨le_rfl, zero_le_one⟩ h9)
  refine ⟨_, hz, by linarith, ?_⟩
  rw [abs_sub_comm] at h6
  exact (le_abs_self _).trans_lt h6

end Site

end IGBlueprint.Lib.N69_1Rch
