import IGBlueprint.Lib.N11_4TgoNer
import IGBlueprint.Lib.N11_4Tgs

/-! # Node 11.4, `TrimGateStmt`: `shutStep`, two gates cut the hull off (T2) -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tga
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Tfr
open IGBlueprint.Lib.N11_4Sqg (Pair Arc RefGate lft rgt)
open IGBlueprint.Lib.N11_4Scw (long)
open IGBlueprint.Lib.N11_4Sqo (rl rl_long)
open IGBlueprint.Lib.N7_3Fin (realPt_mem realPt_zero)

/-- The gates of the two windows have no common points. -/
theorem win_disj {N₁ C₁ N₂ C₂ N₁' C₁' N₂' C₂' : Set Sph} {a₁ b₁ : Curve} {δ₁ : ℝ} {g₁ g₂ : ℂ → Sph}
    (ha : closure half \ (N₁ ∪ C₁) ⊆ N₂ ∪ C₂) (h1 : N₁ ⊆ N₁') (h2 : C₁ ⊆ C₁') (h3 : N₂ ⊆ N₂') (h4 : C₂ ⊆ C₂')
    (G₁ : N11_4Sqg.Good N₁' C₁' a₁ b₁ δ₁ g₁) (o1 : ∀ p ∈ long, g₁ p ∉ N₁' ∪ C₁') (o2 : ∀ p ∈ long, g₂ p ∉ N₂' ∪ C₂') : ∀ p ∈ long, ∀ p' ∈ long, g₁ p ≠ g₂ p' := by
  intro p hp p' hp' e
  have hc : g₁ p ∈ closure half := by
    refine closure_mono ?_ (N11_4Sqo.im_cl G₁.cont hp)
    rintro _ ⟨z, hz, rfl⟩
    by_contra k
    exact G₁.inside z hz.1 hz.2 (Or.inl (Or.inl (Or.inl (Or.inl k))))
  exact o2 p' hp' (e ▸ union_subset_union h3 h4 (ha ⟨hc, fun k => o1 p hp (union_subset_union h1 h2 k)⟩))

/-- **T2.** -/
theorem shutStep : ShutStep := by
  intro d X P c N₀ N C A B δ g S hδ hg
  have ends : ∀ s, pt 0 ∈ X s ∧ pole ∈ X s := fun s => by
    obtain ⟨x, hx, -, e⟩ := (S.seat s).chord
    rw [e]
    exact ⟨⟨0, ⟨le_rfl, zero_le_one⟩, hx.1⟩, ⟨1, ⟨zero_le_one, le_rfl⟩, hx.2.1⟩⟩
  have hc : 0 < c := (S.seat .left).pos
  choose N' C' hN hC hG using fun s => gp_of (S.seat s) (hg s)
  choose G u v L using fun s => lf_of (S.seat s) (ends s.opp).1 (ends s.opp).2 (S.sub s) (hN s) (hC s) S.leaveA (S.leaveB s) (hG s)
  have dinj := (S.seat .left).dinj
  have offN : ∀ s, ∀ p ∈ long, dilation c (g s p) ∉ dilation c '' N₀ := by
    rintro s p hp ⟨w, hw, e⟩
    exact (hG s).off p hp ⟨w, Or.inl (hN s (S.sub s hw)), e⟩
  have offC : ∀ s, ∀ p ∈ long, dilation c (g s p) ∉ dilation c '' C s := by
    rintro s p hp ⟨w, hw, e⟩
    exact (hG s).off p hp ⟨w, Or.inr (hC s hw), e⟩
  have dj : ∀ p ∈ long, ∀ p' ∈ long, dilation c (g .left p) ≠ dilation c (g .right p') := by
    obtain ⟨N₁, C₁, -, n1, c1, G₁⟩ := hg .left
    obtain ⟨N₂, C₂, -, n2, c2, G₂⟩ := hg .right
    have key : ∀ (s : Side) (N₁ C₁ : Set Sph), N s ⊆ N₁ → C s ⊆ C₁ → N11_4Sqg.Good N₁ C₁ (lft (ori s) A (B s)) (rgt (ori s) A (B s)) δ (g s) → ∀ p ∈ long, g s p ∉ N₁ ∪ C₁ := by
      intro s N₁ C₁ n1 c1 G p hp
      obtain ⟨⟨s₀, s₁, a, α, a1, a2, a3⟩, t₀, t₁, b, β, b1, b2, b3⟩ := N11_4Sqo.rails_split G.rails
      rcases N11_4Sqo.inner_or hp with h | h
      · exact (gate_cut G h).2.1
      · rcases N11_4Sqo.rl_cases (ori s) h with k | k
        · rw [k, a3 _ (abs_le.1 hp.1)]; exact a.off _ (a2 (abs_le.1 hp.1))
        · rw [k, b3 _ (abs_le.1 hp.1)]; exact b.off _ (b2 (abs_le.1 hp.1))
    exact fun p hp p' hp' e => win_disj S.apart n1 c1 n2 c2 G₁ (key _ _ _ n1 c1 G₁) (key _ _ _ n2 c2 G₂) p hp p' hp' (dinj e)
  have W : Two d c N₀ A (fun s => dilation c ∘ g s) G u v := ⟨L, (S.seat .left).good.2.1, (S.seat .left).good.2.2, dj⟩
  have wl := N11_4Scw.withRails_sub_long
  -- the rails
  have rail : ∀ s, ∀ w ∈ withRails \ rect, ∃ r ∈ A.trace ∪ (B s).trace, r ∉ N s ∪ C s ∧ dilation c (g s w) = dilation c r := by
    intro s w hw
    have hl := wl hw.1
    have ho : dilation c (g s w) ∉ dilation c '' (N s ∪ C s) := by
      rintro ⟨r, hr, e⟩; exact (hG s).off w hl ⟨r, union_subset_union (hN s) (hC s) hr, e⟩
    have h : w.im = 0 ∨ w.im = 1 := (N11_4Sqo.inner_or hl).resolve_left fun k => hw.2 ⟨hw.1.1, k.2⟩
    obtain ⟨α, -, a2, a3⟩ := (hG s).ra
    obtain ⟨β, -, b2, b3⟩ := (hG s).rb
    rcases N11_4Sqo.rl_cases (ori s) h with k | k
    · have e : dilation c (g s w) = dilation c (A.run (α w.re)) := by have := a3 _ (abs_le.1 hl.1); rwa [← k] at this
      exact ⟨_, Or.inl ⟨_, Ioo_subset_Icc_self (a2 (abs_le.1 hl.1)), rfl⟩, fun k' => ho (e ▸ ⟨_, k', rfl⟩), e⟩
    · have e : dilation c (g s w) = dilation c ((B s).run (β w.re)) := by have := b3 _ (abs_le.1 hl.1); rwa [← k] at this
      exact ⟨_, Or.inr ⟨_, Ioo_subset_Icc_self (b2 (abs_le.1 hl.1)), rfl⟩, fun k' => ho (e ▸ ⟨_, k', rfl⟩), e⟩
  have un : (⋃ j : Fin 2, (dilation c ∘ g (sd j)) '' transverse) = (dilation c ∘ g .left) '' transverse ∪ (dilation c ∘ g .right) '' transverse := by
    ext p
    simp only [mem_iUnion, Fin.exists_fin_two, mem_union]
    rfl
  have te : tipSide d (fun i => dilation c ∘ g (sd i)) = d.f '' Two.T G := by
    show connectedComponentIn (d.region \ ⋃ j : Fin 2, (dilation c ∘ g (sd j)) '' transverse) ((dilation c ∘ g .left) ⟨-2, 1/2⟩) = _
    rw [un]; exact W.tip_eq
  have ext := W.ext
  refine ⟨fun i => ⟨((hG _).cont).mono wl, ((hG _).inj).mono wl, fun z hz => dom (S.seat _) (ends _).1 (ends _).2 (hN _) (hC _) (hG _) z (N11_4Scw.rect_inner hz), fun z hz => ?_⟩, ?_, fun i w hw => ?_,
    fun i w hw => ?_, fun i => ?_, fun i => ?_, ?_, fun Z hZ h1 h2 => ?_, ?_, fun Z hZ h1 h2 i => ?_, N11_4Tgs.shut_foot c hg⟩
  · obtain ⟨r, hr, hn, e⟩ := rail (sd i) z hz
    have e : (dilation c ∘ g (sd i)) z = dilation c r := e
    refine ⟨?_, ?_, fun m hm k => ?_⟩
    · rw [e]
      refine (S.seat (sd i)).off_reg (hr.elim (fun h => Or.inr ((S.seat (sd i)).railA ⟨_, h, rfl⟩)) fun h => Or.inl (Or.inl ((S.seat (sd i)).railB ⟨_, h, rfl⟩)))
    · intro k
      exact offC (sd i) z (wl hz.1) (by have := (S.seat (sd i)).goal; rwa [← k] at this)
    · refine (S.seat (sd i)).marks m hm ?_
      rw [← k, e]; exact ⟨r, ⟨hr, hn⟩, rfl⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', e⟩
    exact dj p (wl hp) p' (wl hp') e.symm
  · rw [te, ← W.sides (sd i) hw]
    have hl := N11_4Scw.rect_sub_long hw
    have hG' := (L (sd i)).up w (N11_4Scw.rect_inner hw)
    show dilation c (g (sd i) w) ∈ _ ↔ _
    rw [show dilation c (g (sd i) w) = d.f (G (sd i) w) from ((L (sd i)).pic w hl).symm]
    exact ⟨fun ⟨x, hx, e⟩ => ext.1.2.2.1.injOn (Two.T_sub hx).1 hG' e ▸ hx, fun h => ⟨_, h, rfl⟩⟩
  · obtain ⟨r, hr, -, e⟩ := rail (sd i) w hw
    exact ⟨r, hr, e.symm⟩
  · exact disjoint_left.2 (by rintro _ ⟨p, hp, rfl⟩ h; exact offN _ p (wl hp) h)
  · exact disjoint_left.2 (by rintro _ ⟨p, hp, rfl⟩ h; exact offC _ p (wl hp) h)
  · rw [te]
    refine W.shut S.conn S.line hc offN ?_
    rintro ⟨w, hw, e⟩
    obtain ⟨w', hw', e'⟩ := (S.seat .left).ends.2
    exact disjoint_left.1 (S.seat .left).pair.disj (S.sub _ hw) (dinj (e'.trans e.symm) ▸ hw')
  · show ∀ᶠ w in 𝓝[half] (pt 0), d.f w ∈ connectedComponentIn (d.region \ ((⋃ j : Fin 2, (dilation c ∘ g (sd j)) '' transverse) ∪ Z)) ((dilation c ∘ g .left) ⟨-2, 1/2⟩)
    rw [un]
    exact W.near hZ (fun s => by cases s; exacts [h1 0, h1 1]) h2
  · rw [te]
    exact mem_of_superset W.T_near.2.2 fun w hw => ⟨w, hw, rfl⟩
  · show (dilation c ∘ g (sd i)) ⟨-2, 1/2⟩ ∈ connectedComponentIn (d.region \ ((⋃ j : Fin 2, (dilation c ∘ g (sd j)) '' transverse) ∪ Z)) ((dilation c ∘ g .left) ⟨-2, 1/2⟩)
    rw [un]
    exact W.base_mem hZ (fun s => by cases s; exacts [h1 0, h1 1]) h2 (sd i)

end IGBlueprint.Lib.N11_4Tga
