import LQGMetric.Topo.SectorRect
import Mathlib.Analysis.Complex.ReImTopology

/-!
# Node 44.2, step `EdgeStep`: chords of the half-plane

`chords_meet`: two compact connected sets in the closed half-plane meet when their real points alternate.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N44_2Fin

/-- A closed box. -/
def box (a b c d : ℝ) : Set ℂ := Icc a b ×ℂ Icc c d

theorem box_compact (a b c d : ℝ) : IsCompact (box a b c d) := isCompact_Icc.reProdIm isCompact_Icc
theorem box_conn (a b c d : ℝ) : IsPreconnected (box a b c d) := by
  have h : Convex ℝ (Icc a b ×ℂ Icc c d) := ((convex_Icc a b).linear_preimage reLm).inter ((convex_Icc c d).linear_preimage imLm)
  exact h.isPreconnected
theorem mem_box {a b c d : ℝ} {z : ℂ} : z ∈ box a b c d ↔ (a ≤ z.re ∧ z.re ≤ b) ∧ c ≤ z.im ∧ z.im ≤ d := Iff.rfl

variable {C N : Set ℂ} {α s β e : ℝ}

theorem chords_right (hC : IsCompact C) (hCc : IsPreconnected C) (hCH : ∀ z ∈ C, 0 ≤ z.im) (hN : IsCompact N) (hNc : IsPreconnected N)
    (hNH : ∀ z ∈ N, 0 ≤ z.im) (hα : (α : ℂ) ∈ C) (hβ : (β : ℂ) ∈ C) (hs : (s : ℂ) ∈ N) (he : (e : ℂ) ∈ N) (h1 : α < s) (h2 : s < β)
    (h3 : β < e) : (C ∩ N).Nonempty := by
  obtain ⟨R, hR⟩ := (hC.union hN).isBounded.subset_closedBall 0
  have hre : ∀ z ∈ C ∪ N, |z.re| ≤ R ∧ |z.im| ≤ R := fun z hz => by
    have h := mem_closedBall_zero_iff.1 (hR hz)
    exact ⟨(abs_re_le_norm z).trans h, (abs_im_le_norm z).trans h⟩
  have r1 := abs_le.1 (hre _ (.inl hα)).1
  have r2 := abs_le.1 (hre _ (.inl hβ)).1
  have r3 := abs_le.1 (hre _ (.inr hs)).1
  have r4 := abs_le.1 (hre _ (.inr he)).1
  simp only [ofReal_re] at r1 r2 r3 r4
  have hR0 : 0 < R := by linarith [r1.1, r4.2]
  set L : Set ℂ := box (-(R + 1)) α (-(1/2)) (-(1/2)) ∪ (box α α (-(1/2)) 0 ∪ (C ∪ (box β β (-(1/2)) 0 ∪ box β (R + 1) (-(1/2)) (-(1/2))))) with hL
  set M : Set ℂ := box s s (-1) 0 ∪ (N ∪ (box e e (-(1/4)) 0 ∪ (box e (R + 1/2) (-(1/4)) (-(1/4)) ∪ box (R + 1/2) (R + 1/2) (-(1/4)) (R + 1)))) with hM
  have cL : IsCompact L := (box_compact _ _ _ _).union ((box_compact _ _ _ _).union (hC.union ((box_compact _ _ _ _).union (box_compact _ _ _ _))))
  have cM : IsCompact M := (box_compact _ _ _ _).union (hN.union ((box_compact _ _ _ _).union ((box_compact _ _ _ _).union (box_compact _ _ _ _))))
  have pL : IsPreconnected L := by
    refine (box_conn _ _ _ _).union (⟨α, -(1/2)⟩ : ℂ) ?_ (.inl ?_) ((box_conn _ _ _ _).union (α : ℂ) ?_ (.inl hα) (hCc.union (β : ℂ) hβ (.inl ?_)
      ((box_conn _ _ _ _).union (⟨β, -(1/2)⟩ : ℂ) ?_ ?_ (box_conn _ _ _ _))))
    all_goals rw [mem_box]; simp only [ofReal_re, ofReal_im]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [r1.1, r1.2, r2.1, r2.2]
  have pM : IsPreconnected M := by
    refine (box_conn _ _ _ _).union (s : ℂ) ?_ (.inl hs) (hNc.union (e : ℂ) he (.inl ?_) ((box_conn _ _ _ _).union (⟨e, -(1/4)⟩ : ℂ) ?_ (.inl ?_)
      ((box_conn _ _ _ _).union (⟨R + 1/2, -(1/4)⟩ : ℂ) ?_ ?_ (box_conn _ _ _ _))))
    all_goals rw [mem_box]; simp only [ofReal_re, ofReal_im]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [r4.1, r4.2]
  have sL : L ⊆ LQGMetric.RectCross.rect (-(R + 1)) (R + 1) (-1) (R + 1) := by
    rintro z (h | h | h | h | h)
    · rw [mem_box] at h; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · rw [mem_box] at h; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · have h0 := hCH z h
      have h1 := abs_le.1 (hre z (.inl h)).1
      have h2 := abs_le.1 (hre z (.inl h)).2
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · rw [mem_box] at h; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · rw [mem_box] at h; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have sM : M ⊆ LQGMetric.RectCross.rect (-(R + 1)) (R + 1) (-1) (R + 1) := by
    rintro z (h | h | h | h | h)
    · rw [mem_box] at h; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · have h0 := hNH z h
      have h1 := abs_le.1 (hre z (.inr h)).1
      have h2 := abs_le.1 (hre z (.inr h)).2
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · rw [mem_box] at h; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · rw [mem_box] at h; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · rw [mem_box] at h; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  obtain ⟨z, hz1, hz2⟩ := LQGMetric.Sector.lr_tb_meet (by linarith) (by linarith) cL pL sL
    ⟨⟨-(R + 1), -(1/2)⟩, .inl (mem_box.2 ⟨⟨le_rfl, by dsimp; linarith⟩, le_rfl, le_rfl⟩), rfl⟩
    ⟨⟨R + 1, -(1/2)⟩, .inr (.inr (.inr (.inr (mem_box.2 ⟨⟨by dsimp; linarith, le_rfl⟩, le_rfl, le_rfl⟩)))), rfl⟩ cM pM sM
    ⟨⟨R + 1/2, R + 1⟩, .inr (.inr (.inr (.inr (mem_box.2 ⟨⟨le_rfl, le_rfl⟩, by dsimp; linarith, le_rfl⟩)))), rfl⟩
    ⟨⟨s, -1⟩, .inl (mem_box.2 ⟨⟨le_rfl, le_rfl⟩, le_rfl, by dsimp; linarith⟩), rfl⟩
  have out : ∀ z ∈ C ∪ N, 0 ≤ z.im ∧ -R ≤ z.re ∧ z.re ≤ R := fun z hz =>
    ⟨hz.elim (hCH z) (hNH z), (abs_le.1 (hre z hz).1).1, (abs_le.1 (hre z hz).1).2⟩
  have real : ∀ x : ℝ, z.re = x → z.im = 0 → z = x := fun x h1 h2 => Complex.ext (by simpa using h1) (by simpa using h2)
  by_contra hne
  rcases hz1 with h | h | h | h | h
  · rcases hz2 with g | g | g | g | g
    · rw [mem_box] at h g; linarith
    · have := (out z (.inr g)).1; rw [mem_box] at h; linarith
    all_goals rw [mem_box] at h g; linarith
  · rcases hz2 with g | g | g | g | g
    · rw [mem_box] at h g; linarith
    · have h0 := (out z (.inr g)).1
      rw [mem_box] at h
      have : z = (α : ℂ) := real α (by linarith) (by linarith)
      exact hne ⟨z, this ▸ hα, g⟩
    all_goals rw [mem_box] at h g; linarith
  · have h0 := out z (.inl h)
    rcases hz2 with g | g | g | g | g
    · rw [mem_box] at g
      have : z = (s : ℂ) := real s (by linarith) (by linarith)
      exact hne ⟨z, h, this ▸ hs⟩
    · exact hne ⟨z, h, g⟩
    · rw [mem_box] at g
      have : z = (e : ℂ) := real e (by linarith) (by linarith)
      exact hne ⟨z, h, this ▸ he⟩
    · rw [mem_box] at g; linarith
    · rw [mem_box] at g; linarith
  · rcases hz2 with g | g | g | g | g
    · rw [mem_box] at h g; linarith
    · have h0 := (out z (.inr g)).1
      rw [mem_box] at h
      have : z = (β : ℂ) := real β (by linarith) (by linarith)
      exact hne ⟨z, this ▸ hβ, g⟩
    all_goals rw [mem_box] at h g; linarith
  · rcases hz2 with g | g | g | g | g
    · rw [mem_box] at h g; linarith
    · have := (out z (.inr g)).1; rw [mem_box] at h; linarith
    all_goals rw [mem_box] at h g; linarith

/-- **Alternating chords meet.** -/
theorem chords_meet (hC : IsCompact C) (hCc : IsPreconnected C) (hCH : ∀ z ∈ C, 0 ≤ z.im) (hN : IsCompact N) (hNc : IsPreconnected N)
    (hNH : ∀ z ∈ N, 0 ≤ z.im) (hα : (α : ℂ) ∈ C) (hβ : (β : ℂ) ∈ C) (hs : (s : ℂ) ∈ N) (he : (e : ℂ) ∈ N) (h1 : α < s) (h2 : s < β)
    (h3 : e < α ∨ β < e) : (C ∩ N).Nonempty := by
  rcases h3 with h3 | h3
  · set r : ℂ → ℂ := fun z => -(starRingEnd ℂ) z with hr
    have rc : Continuous r := by fun_prop
    have ri : ∀ z, r (r z) = z := fun z => by simp [hr]
    have rx : ∀ x : ℝ, r x = ((-x : ℝ) : ℂ) := fun x => by simp [hr]
    have him : ∀ z, (r z).im = z.im := fun z => by simp [hr]
    obtain ⟨z, ⟨u, hu, hu'⟩, v, hv, hv'⟩ := chords_right (C := r '' C) (N := r '' N) (α := -β) (s := -s) (β := -α) (e := -e) (hC.image rc)
      (hCc.image r rc.continuousOn) (by rintro _ ⟨z, hz, rfl⟩; rw [him]; exact hCH z hz) (hN.image rc) (hNc.image r rc.continuousOn)
      (by rintro _ ⟨z, hz, rfl⟩; rw [him]; exact hNH z hz) ⟨_, hβ, rx β⟩ ⟨_, hα, rx α⟩ ⟨_, hs, rx s⟩ ⟨_, he, rx e⟩ (by linarith) (by linarith)
      (by linarith)
    have huv : u = v := by rw [← ri u, ← ri v, hu', hv']
    exact ⟨u, hu, huv ▸ hv⟩
  · exact chords_right hC hCc hCH hN hNc hNH hα hβ hs he h1 h2 h3

end IGBlueprint.Lib.N44_2Fin
