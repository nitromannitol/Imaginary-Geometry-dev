import IGBlueprint.Lib.N74_3Fin
import IGBlueprint.Lib.N76_6Fin
import IGBlueprint.Lib.N78_MzkUnc
import IGBlueprint.S53Dual

/-!
# Piece 28.K1, proof, part 1: arcs shared by the sheets of the two walls

`Sec a c`: the right wall `a` and the left wall `c` of one lift. Either no arc of `c` lies on the next sheet of `a`, or (at the threshold
weight) `c` *is* the next sheet of `a`. `Sec.opp`: two walls never run through a common arc in opposite directions, on any sheets.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function

namespace MoT.S28K1

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N29_5Fin (Below below_deck deck_zero_comp mem_range_of_notMem)
open IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N77_2Fin (below_trans range_sub sub_trans proper_deck proper_time range_time arc_time)

/-- The two walls of one lift: `a` is the right (lower) wall, `c` the left (upper) wall. -/
structure Sec (a c : Passage) : Prop where
  str : Str a c
  nxt : Str c (a.translate 1) ∨ ∃ o : ℝ ≃o ℝ, c.pos = (deck 1 ∘ a.pos) ∘ o

/-- An arc of `f` lies on the line `g`. -/
def Shr (f g : ℝ → ℂ) : Prop := ∃ u v : ℝ, u < v ∧ f '' Icc u v ⊆ range g

variable {a c : Passage} {f g h : ℝ → ℂ}

theorem pos_translate (a : Passage) (n : ℤ) : (a.translate n).pos = deck n ∘ a.pos := rfl

theorem deck_deck (m n : ℤ) (f : ℝ → ℂ) : deck m ∘ deck n ∘ f = deck (m + n) ∘ f := by
  funext t; simp only [comp_apply, IGBlueprint.deck]; push_cast; ring

/-- A common point of the outer two of three ordered lines is on the middle one. -/
theorem squeeze_pt (hf : ProperLine f) (hg : ProperLine g) (hh : ProperLine h) (h1 : Below f g) (h2 : Below g h) {z : ℂ}
    (hz : z ∈ range f) (hz' : z ∈ range h) : z ∈ range g := by
  obtain ⟨s, rfl⟩ := hz
  obtain ⟨t, e⟩ := hz'
  exact mem_range_of_notMem hg (h1.down hf s) (e ▸ h2.up hh t)

/-- An arc which the middle line has with the outer one is... on both: arcs shared by the outer lines lie on the middle one. -/
theorem Shr.squeeze (hf : ProperLine f) (hg : ProperLine g) (hh : ProperLine h) (h1 : Below f g) (h2 : Below g h)
    (H : Shr f h) : Shr f g := by
  obtain ⟨u, v, huv, hs⟩ := H
  exact ⟨u, v, huv, fun z hz => squeeze_pt hf hg hh h1 h2 (image_subset_range _ _ hz) (hs hz)⟩

theorem Shr.squeeze' (hf : ProperLine f) (hg : ProperLine g) (hh : ProperLine h) (h1 : Below f g) (h2 : Below g h)
    (H : Shr h f) : Shr h g := by
  obtain ⟨u, v, huv, hs⟩ := H
  exact ⟨u, v, huv, fun z hz => squeeze_pt hf hg hh h1 h2 (hs hz) (image_subset_range _ _ hz)⟩

theorem Shr.deck (H : Shr f g) (n : ℤ) : Shr (deck n ∘ f) (deck n ∘ g) := by
  obtain ⟨u, v, huv, hs⟩ := H
  exact ⟨u, v, huv, (sub_trans n).2 hs⟩

theorem Shr.time (o : ℝ ≃o ℝ) (H : Shr (f ∘ o) g) : Shr f g := by
  obtain ⟨u, v, huv, hs⟩ := H
  exact ⟨o u, o v, o.strictMono huv, by rwa [arc_time] at hs⟩

theorem Shr.time' (o : ℝ ≃o ℝ) (H : Shr f (g ∘ o)) : Shr f g := by
  obtain ⟨u, v, huv, hs⟩ := H
  exact ⟨u, v, huv, by rwa [range_time] at hs⟩

/-- A clock which runs along `f` inside `S` gives an arc. -/
theorem arc_of_clock {S : Set ℂ} {α : ℝ → ℝ} {u v : ℝ} (huv : u < v) (hc : ContinuousOn α (Ioo u v)) (hi : InjOn α (Ioo u v))
    (h : ∀ x ∈ Ioo u v, f (α x) ∈ S) : ∃ s t : ℝ, s < t ∧ f '' Icc s t ⊆ S := by
  obtain ⟨x, hx, hxv⟩ := exists_between huv
  obtain ⟨y, hy, hyv⟩ := exists_between hxv
  have hsub : uIcc x y ⊆ Ioo u v := by
    rw [uIcc_of_le hy.le]; exact fun w hw => ⟨hx.trans_le hw.1, hw.2.trans_lt hyv⟩
  have hne : α x ≠ α y := fun e => hy.ne (hi (hsub left_mem_uIcc) (hsub right_mem_uIcc) e)
  have h1 := intermediate_value_uIcc (hc.mono hsub)
  refine ⟨min (α x) (α y), max (α x) (α y), min_lt_max.2 hne, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨p, hp, rfl⟩ := h1 hw
  exact h p (hsub hp)

/-- A path inside a line has a continuous clock on it. -/
theorem clock_on (hg : ProperLine g) {k : ℝ → ℂ} {S : Set ℝ} (hk : ContinuousOn k S) (h : ∀ x ∈ S, k x ∈ range g) :
    ContinuousOn (fun x => invFun g (k x)) S ∧ ∀ x ∈ S, g (invFun g (k x)) = k x := by
  have hv : ∀ x ∈ S, g (invFun g (k x)) = k x := fun x hx => Function.invFun_eq (h x hx)
  exact ⟨(N29_9Fin.line_embedding hg).isEmbedding.continuousOn_iff.2 (hk.congr hv), hv⟩

theorem Shr.swap (hf : ProperLine f) (hg : ProperLine g) (H : Shr f g) : Shr g f := by
  obtain ⟨u, v, huv, h⟩ := H
  obtain ⟨h1, h2⟩ := clock_on hg (k := f) (S := Ioo u v) hf.cont.continuousOn fun x hx => h ⟨x, Ioo_subset_Icc_self hx, rfl⟩
  exact arc_of_clock huv h1 (fun x hx y hy e => hf.inj (by rw [← h2 x hx, ← h2 y hy]; exact congrArg g e))
    fun x hx => ⟨x, (h2 x hx).symm⟩

/-- `f` and `g` run through a common arc in opposite directions. -/
def Opp (f g : ℝ → ℂ) : Prop := ∃ (u v : ℝ) (α β : ℝ → ℝ), u < v ∧ StrictMonoOn α (Ioo u v) ∧ StrictAntiOn β (Ioo u v) ∧
  ContinuousOn α (Ioo u v) ∧ ContinuousOn β (Ioo u v) ∧ ∀ x ∈ Ioo u v, f (α x) = g (β x)

theorem Opp.symm (H : Opp f g) : Opp g f := by
  obtain ⟨u, v, α, β, huv, h1, h2, h3, h4, h5⟩ := H
  have hm : MapsTo (fun x : ℝ => -x) (Ioo (-v) (-u)) (Ioo u v) := fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩
  exact ⟨-v, -u, fun x => β (-x), fun x => α (-x), by linarith, fun x hx y hy hxy => h2 (hm hy) (hm hx) (neg_lt_neg hxy),
    fun x hx y hy hxy => h1 (hm hy) (hm hx) (neg_lt_neg hxy), h4.comp continuous_neg.continuousOn hm,
    h3.comp continuous_neg.continuousOn hm, fun x hx => (h5 _ (hm hx)).symm⟩

theorem Opp.shr (H : Opp f g) : Shr f g := by
  obtain ⟨u, v, α, β, huv, h1, h2, h3, h4, h5⟩ := H
  exact arc_of_clock huv h3 h1.injOn fun x hx => ⟨_, (h5 x hx).symm⟩

theorem Opp.deck (H : Opp f g) (n : ℤ) : Opp (deck n ∘ f) (deck n ∘ g) := by
  obtain ⟨u, v, α, β, huv, h1, h2, h3, h4, h5⟩ := H
  exact ⟨u, v, α, β, huv, h1, h2, h3, h4, fun x hx => congrArg _ (h5 x hx)⟩

theorem Opp.time (o : ℝ ≃o ℝ) (H : Opp (f ∘ o) g) : Opp f g := by
  obtain ⟨u, v, α, β, huv, h1, h2, h3, h4, h5⟩ := H
  exact ⟨u, v, o ∘ α, β, huv, o.strictMono.comp_strictMonoOn h1, h2, o.continuous.comp_continuousOn h3, h4, h5⟩

theorem not_opp_self (hf : ProperLine f) : ¬ Opp f f := by
  rintro ⟨u, v, α, β, huv, h1, h2, h3, h4, h5⟩
  obtain ⟨x, hx, hxv⟩ := exists_between huv
  obtain ⟨y, hy, hyv⟩ := exists_between hxv
  have mx : x ∈ Ioo u v := ⟨hx, hxv⟩
  have my : y ∈ Ioo u v := ⟨hx.trans hy, hyv⟩
  have := h1 mx my hy
  rw [hf.inj (h5 x mx), hf.inj (h5 y my)] at this
  exact (h2 mx my hy).not_gt this

namespace Sec

variable (H : Sec a c)
include H

theorem baa : Below a.pos (deck 1 ∘ a.pos) := H.str.h1.trans H.str.h2

theorem na (n : ℤ) (hn : n ≠ 0) : ¬ Shr a.pos (deck n ∘ a.pos) := by
  have la := H.str.la
  have key : ∀ m : ℤ, 1 ≤ m → ¬ Shr a.pos (IGBlueprint.deck m ∘ a.pos) := fun m hm hs => by
    have h1 := hs.squeeze la H.str.lc (proper_deck la m) H.str.h1 (H.str.h2.trans (below_deck la H.baa hm))
    obtain ⟨u, v, huv, h⟩ := h1
    exact H.str.na u v huv h
  have key' : ∀ m : ℤ, 1 ≤ m → ¬ Shr (IGBlueprint.deck m ∘ a.pos) a.pos := fun m hm hs => key m hm (hs.swap (proper_deck la m) la)
  rcases lt_or_gt_of_ne hn with h0 | h0
  · intro hs
    refine key' (-n) (by omega) ?_
    have := hs.deck (-n)
    rwa [deck_deck, neg_add_cancel, deck_zero_comp] at this
  · exact key n (by omega)

/-- An arc of `c` on a sheet of `a`: only at the threshold, and only the next sheet. -/
theorem ca {n : ℤ} (hs : Shr c.pos (IGBlueprint.deck n ∘ a.pos)) : n = 1 ∧ ∃ o : ℝ ≃o ℝ, c.pos = (IGBlueprint.deck 1 ∘ a.pos) ∘ o := by
  have la := H.str.la
  have lc := H.str.lc
  rcases lt_trichotomy n 1 with h | h | h
  · exfalso
    have h0 : Below (IGBlueprint.deck n ∘ a.pos) a.pos := by
      have := below_deck la H.baa (show n ≤ 0 by omega); rwa [deck_zero_comp] at this
    obtain ⟨u, v, huv, h1⟩ := hs.squeeze' (proper_deck la n) la lc h0 H.str.h1
    exact H.str.nc u v huv h1
  · subst h
    refine ⟨rfl, ?_⟩
    rcases H.nxt with h1 | h1
    · obtain ⟨u, v, huv, h2⟩ := hs
      exact absurd h2 (h1.na u v huv)
    · exact h1
  · exfalso
    have h0 := below_deck la H.baa h.le
    have h1 := hs.squeeze lc (proper_deck la 1) (proper_deck la n) H.str.h2 h0
    rcases H.nxt with h2 | ⟨o, h2⟩
    · obtain ⟨u, v, huv, h3⟩ := h1
      exact h2.na u v huv h3
    · rw [h2] at hs
      have h3 := hs.time.deck (-1)
      rw [deck_deck, deck_deck, neg_add_cancel, deck_zero_comp] at h3
      exact H.na _ (by omega) h3

theorem ac {n : ℤ} (hs : Shr a.pos (IGBlueprint.deck n ∘ c.pos)) : n = -1 ∧ ∃ o : ℝ ≃o ℝ, c.pos = (IGBlueprint.deck 1 ∘ a.pos) ∘ o := by
  have h1 := (hs.swap H.str.la (proper_deck H.str.lc n)).deck (-n)
  rw [deck_deck, neg_add_cancel, deck_zero_comp] at h1
  obtain ⟨h2, h3⟩ := H.ca h1
  exact ⟨by omega, h3⟩

theorem nc (n : ℤ) (hn : n ≠ 0) : ¬ Shr c.pos (IGBlueprint.deck n ∘ c.pos) := by
  have la := H.str.la
  have lc := H.str.lc
  have hcc : Below c.pos (IGBlueprint.deck 1 ∘ c.pos) := H.str.h2.trans (below_trans la lc H.str.h1 1)
  have key : ∀ m : ℤ, 1 ≤ m → ¬ Shr c.pos (IGBlueprint.deck m ∘ c.pos) := fun m hm hs => by
    have h0 : Below (IGBlueprint.deck 1 ∘ a.pos) (IGBlueprint.deck m ∘ c.pos) :=
      (below_trans la lc H.str.h1 1).trans (below_deck lc hcc hm)
    obtain ⟨-, o, h2⟩ := H.ca (hs.squeeze lc (proper_deck la 1) (proper_deck lc m) H.str.h2 h0)
    rw [h2, ← comp_assoc] at hs
    have h3 := (hs.time.time').deck (-1)
    rw [deck_deck, deck_deck, deck_deck, neg_add_cancel, deck_zero_comp] at h3
    exact H.na _ (by omega) h3
  rcases lt_or_gt_of_ne hn with h0 | h0
  · intro hs
    refine key (-n) (by omega) ?_
    have := (hs.swap lc (proper_deck lc n)).deck (-n)
    rwa [deck_deck, neg_add_cancel, deck_zero_comp] at this
  · exact key n (by omega)

/-- **No common arc in opposite directions**, on any sheets: right wall and right wall. -/
theorem opp_aa (n : ℤ) : ¬ Opp a.pos (IGBlueprint.deck n ∘ a.pos) := fun h => by
  by_cases hn : n = 0
  · subst hn; rw [deck_zero_comp] at h; exact not_opp_self H.str.la h
  · exact H.na n hn h.shr

theorem opp_cc (n : ℤ) : ¬ Opp c.pos (IGBlueprint.deck n ∘ c.pos) := fun h => by
  by_cases hn : n = 0
  · subst hn; rw [deck_zero_comp] at h; exact not_opp_self H.str.lc h
  · exact H.nc n hn h.shr

theorem opp_ca (n : ℤ) : ¬ Opp c.pos (IGBlueprint.deck n ∘ a.pos) := fun h => by
  obtain ⟨rfl, o, h2⟩ := H.ca h.shr
  rw [h2] at h
  exact not_opp_self (proper_deck H.str.la 1) h.time

theorem opp_ac (n : ℤ) : ¬ Opp a.pos (IGBlueprint.deck n ∘ c.pos) := fun h => by
  have h1 := h.symm.deck (-n)
  rw [deck_deck, neg_add_cancel, deck_zero_comp] at h1
  exact H.opp_ca _ h1

end Sec

end MoT.S28K1
