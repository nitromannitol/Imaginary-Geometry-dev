import IGBlueprint.Lib.N11_4TfaCut
import IGBlueprint.Lib.N11_4TfaArm
import IGBlueprint.Lib.N11_4TfaRtw

/-! # Node 11.4, the third gate: `SetStepW .redraw`

The clauses of `ReadsW` for one chord from its two strands (`N11_4TfaCut`), the clauses of the near flanks (`N11_4TfaStr`), the arcs and the box
(`N11_4TfaArm`), and the fixed set (`N11_4TfaEps`). -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tfa
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg

local notation "I" => unitInterval

variable {J₀ J₁ : Junction} {x : MidChord} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}

/-- **What the labels say about one chord.** -/
theorem reads_of (E : MidChord.Ends J₀ J₁) {N : Set Sph} {ε : ℝ} (X : Fixed J₁ N ε) (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hx : HalfFlanks x) :
    ReadsW J₀ J₁ .redraw N (arcQ J₁) ε x := by
  have hJ := E.ok₁
  have hL := hJ.pos
  obtain ⟨O, o1, o2, o3⟩ := X.open'
  have hN := X.fat.near
  have hH : ∀ t, hid J₁ t ⊆ N := fun t p hp => o3 ⟨o2 (Or.inr (mem_iUnion.2 ⟨t, hp⟩)), hid_sub hJ t hp⟩
  have R := X.room
  -- the two flanks
  choose s τ T S hs vs os using fun t => chord_strand hJ X t (hx t).1 (hx t).2 (ok.flanks₁ t)
  choose r r1 r2 vr or using fun t => other_cut E ok hx t (S t).reach
  set F : Side → ℝ → Sph := fun t => path J₁ x.D₁ (x.c t) with hF
  have hup : ∀ t u, up J₁ x.D₁ (F t u) = (x.c t).run (dir J₁ u) := fun t u => up_path J₁ x.D₁ (x.c t) u
  have hk : keyArcs J₁ x = fun t => seg (F t) 0 (τ t) := funext fun t => near_eq (S t).τI (S t).reach (S t).top
  -- the record
  have he : J₁.e ≠ J₀.e := E.other.symm
  have hrec := fun t => by
    refine rec_eq (J := J₁) (D := x.D₁) (c := x.c t) (e' := J₀.e) he
      (g := fun e => if e = J₀.e then cutOf J₀ .redraw t x.D₀ else cutOf J₁ .redraw t x.D₁) (hx t).2 (fun e => ?_) (S t).s0 (S t).sτ (r1 t)
      ((hs t).trans_le (r1 t)) (r2 t) ?_ ?_ ?_ ?_ (S t).reach (S t).top
    · by_cases h : e = J₀.e
      · rw [ite_eq_left h]; exact cutOf_closed E.ok₀ t x.D₀
      · rw [ite_eq_right h]; exact cutOf_closed E.ok₁ t x.D₁
    · show _ ∈ ite _ _ _
      rw [ite_eq_right he]; exact vs t
    · show ∀ u ∈ I, s t < u → _ ∉ ite _ _ _
      rw [ite_eq_right he]; exact os t
    · show _ ∈ ite _ _ _
      rw [ite_eq_left rfl]; exact vr t
    · show ∀ u ∈ I, u < r t → _ ∉ ite _ _ _
      rw [ite_eq_left rfl]; exact or t
  have hr : recArcs J₁ (trim J₀ J₁ .redraw x) = fun t => seg (F t) (s t) (τ t) := funext fun t => (hrec t).1
  have hH' : ∀ t, hid J₁ t ⊆ lev J₁ 5 := fun t => (hH t).trans hN
  have h0 : ∀ t, 0 < τ t := fun t => (S t).s0.trans_lt (hs t)
  have tr : ∀ t, (seg (F t) 0 (τ t)).trace = F t '' Icc 0 (τ t) := fun t => trace_seg (S t).cont le_rfl (h0 t).le (S t).τI.2
  -- the middle arcs are far from the near flanks
  have hmid : ∀ p ∈ midM J₁, (∀ t, p ∉ (seg (F t) 0 (τ t)).trace) ∧ ∀ q ∈ core J₁ N (fun t => seg (F t) 0 (τ t)), 2 * ε ≤ rdist J₁ p q := fun p hp => by
    obtain ⟨m1, m2, m3⟩ := X.mid p hp
    have cov : ∀ t, (seg (F t) 0 (τ t)).trace ⊆ N ∪ arcQ J₁ t := fun t => by
      rw [tr]; rintro _ ⟨u, hu, rfl⟩
      exact ((S t).cover hu).imp (fun h => hH t h) id
    refine ⟨fun t h => (cov t h).elim m1 (m2 t), fun q hq => m3 q ?_⟩
    rcases hq with hq | hq
    · exact Or.inl hq
    · obtain ⟨t, u, hu, rfl, -⟩ := mem_iUnion.1 hq
      exact (cov t ⟨u, hu, rfl⟩).imp id fun h => mem_iUnion.2 ⟨t, h⟩
  refine ⟨?_, ?_, fun t => ?_, ⟨up J₁ x.D₁ '' (O ∪ (closure half)ᶜ), ?_, ?_, ?_⟩, fun t p hp => ?_, fun m hm => ?_, fun t => ?_, box_lev hJ trivial, fun m hm t => ?_⟩
  · rw [hk]; exact flk_of R hN hH S
  · rw [hk, hr]; exact alike_of R hN hH S
  · rw [hk]
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨u, hu, rfl, -, v, hv, h8⟩ := (mem_front J₁ (S t).cont (S t).inj le_rfl (h0 t) (S t).τI.2).1 hp
    rw [hup]
    exact (hrec t).2 u ⟨((S t).after (hH' t) hL hv.1 h8).trans hv.2, hu.2.trans (r1 t)⟩
  · obtain ⟨H, h⟩ := up_homeo J₁ x.D₁
    rw [show (up J₁ x.D₁ : Sph → Sph) = H from funext fun p => (h p).symm]
    exact H.isOpenMap _ (o1.union isClosed_closure.isOpen_compl)
  · rw [hull_eq]
    refine image_mono ?_
    rintro p (h | h)
    · by_cases k : p ∈ closure half
      · exact Or.inl (o2 (Or.inl ⟨h, k⟩))
      · exact Or.inr k
    · exact Or.inl (o2 (Or.inr h))
  · rintro p ⟨hp, k⟩
    rw [mem_up] at hp ⊢
    have h1 : dn J₁ x.D₁ p ∈ closure half := N11_4Tff.dil_cl (Real.exp_pos _) k
    exact hp.elim (fun h => o3 ⟨h, h1⟩) fun h => absurd h1 h
  · obtain ⟨u, hu, rfl⟩ := cut_eq (cutOf_closed hJ t x.D₁) (S t).sI (vs t) (os t) p hp
    rw [hull_eq, ← hup]
    exact mem_image_of_mem _ (Or.inr (mem_iUnion.2 ⟨t, (S t).early u hu⟩))
  · rintro p ⟨hp, h15⟩
    rw [mem_up] at h15 ⊢
    obtain ⟨γ, g1, g2, g3, g4⟩ := (arc_path hJ hm).2 p hp h15
    rw [hk]
    refine ⟨γ, g1, g2, g3, fun u hu => ⟨subset_closure (midM_half hJ (g4 u hu)), fun k => ?_, (hmid _ (g4 u hu)).1, (hmid _ (g4 u hu)).2⟩⟩
    exact far_off_half J₁ (k ▸ midM_half hJ (g4 u hu))
  · rintro p ⟨hp, h15⟩
    obtain ⟨u, hu, rfl⟩ := (trace_path J₁ (x.c t)).1 hp
    rw [mem_up] at h15 ⊢
    rw [hk]
    exact unseen R hN hH S t hu h15
  · rw [disjoint_left]
    intro p hp hq
    have h2 := mem_up.1 (box_lev (κ := .redraw) hJ trivial hp)
    have h3 := box_dn hp
    obtain ⟨u, hu, rfl⟩ := (trace_path J₁ (x.c t)).1 hq
    rcases le_total u (s t) with h | h
    · exact box_hid hJ t h3 ((S t).early u ⟨hu.1, h⟩)
    · rcases le_total u (T t) with k | k
      · exact box_arcQ hJ (arc_path hJ hm).1 t h3 ((S t).arc u ⟨h, k⟩ (lev_cap J₁ _ (lev_mono hL (by norm_num) h2)))
      · exact (S t).far u ⟨k, hu.2⟩ (lev_mono hL (by norm_num) h2)

/-- **`SetStepW`**, for the shape which is used. -/
theorem setStepW : SetStepW .redraw := by
  intro J₀ J₁ E _ _ r₀ r₁ _ _ ρ _ N₀ B₀
  by_cases h : ∃ x : MidChord, x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ ∧ HalfFlanks x
  · obtain ⟨x, ok, hx⟩ := h
    obtain ⟨N, ε, X⟩ := exists_fixed E.ok₁ fun t ht => by
      have := use_go E.ok₁ ht (hx t).1 (hx t).2 (ok.flanks₁ t)
      exact ⟨this.1, this.2.1⟩
    exact ⟨N, _, ε, X.fat, X.pos, fun x ok hx => reads_of E X ok hx⟩
  · obtain ⟨N, X⟩ := exists_plain J₁
    exact ⟨N, _, 1, X, one_pos, fun x ok hx => absurd ⟨x, ok, hx⟩ h⟩

end IGBlueprint.Lib.N11_4Tfa
