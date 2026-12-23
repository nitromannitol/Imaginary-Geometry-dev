import IGBlueprint.Lib.N79_1RulPasDsk
import IGBlueprint.Lib.N79_1RulMovCrv
import IGBlueprint.Lib.N6_4Retime

/-!
# Step 1b of 79.1, `PassStep`: the walks

A walk which comes near the outer edge, or ends at the last contact, visits all contacts of the two walls in their order (`Stage.visit`). So it visits
the disks one after the other (`Stage.passes`), and up to the last contact it is determined by its pieces in the complete disks (`Stage.determined`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology

namespace IGBlueprint.Lib.N79_1RulPas

open IGBlueprint N29_1 N29_5Fin N79_1Rul N79_1RulHld N79_1RulMov

variable {I : AnnularCut} {A L N : Curve} {second : Bool} {f g : ℝ → ℂ} {e e' s₀ s₀' H Y Y' ρ σ : ℝ}

namespace Stage

variable (S : Stage I A second f g e e' s₀ s₀' H Y Y' ρ σ)
include S

/-- The path of a walk in the plane. -/
theorem path (hL : Walk I A second L) : (∀ t ∈ Icc (0 : ℝ) 1, L.run t = pt (value (L.run t))) ∧
    ContinuousOn (fun t => value (L.run t)) (Icc 0 1) ∧ InjOn (fun t => value (L.run t)) (Icc 0 1) ∧
    value (L.run 0) = (H : ℂ) * Complex.I ∧
    ∀ t ∈ Icc (0 : ℝ) 1, value (L.run t) ∈ closure (Gap f g) ∧ 0 ≤ (value (L.run t)).re := by
  have h : ∀ t ∈ Icc (0 : ℝ) 1, ∃ z : ℂ, L.run t = pt z ∧ z ∈ closure (Gap f g) ∧ 0 ≤ z.re := by
    intro t ht
    obtain ⟨h1, h2⟩ := hL.2.2 ⟨t, ht, rfl⟩
    rw [S.gap] at h1
    rcases h2 with ⟨z, hz, he⟩ | ⟨z, hz, he⟩
    · exact ⟨z, he.symm, closure_pt.1 (by rw [he]; exact h1), hz.1.le⟩
    · have hz : z.re = 0 := hz
      exact ⟨z, he.symm, closure_pt.1 (by rw [he]; exact h1), hz.ge⟩
  have hp : ∀ t ∈ Icc (0 : ℝ) 1, L.run t = pt (value (L.run t)) := fun t ht => by obtain ⟨z, hz, -⟩ := h t ht; rw [hz]; rfl
  refine ⟨hp, ?_, fun a ha b hb hab => hL.1 ha hb ?_, ?_, fun t ht => ?_⟩
  · rw [pt_emb.isInducing.continuousOn_iff]
    exact ((N17_2Window.continuous_run L).continuousOn (s := Icc 0 1)).congr fun t ht => (hp t ht).symm
  · have hab : value (L.run a) = value (L.run b) := hab
    rw [hp a ha, hp b hb, hab]
  · rw [show L.run 0 = _ from hL.2.1.trans S.start]; rfl
  · obtain ⟨z, hz, h1, h2⟩ := h t ht
    rw [hz]; exact ⟨h1, h2⟩

/-- **The contacts are visited in order.** -/
theorem visit (hL : Walk I A second L) (hend : ρ < (value (L.run 1)).re ∨ L.finish = pt (dev f s₀ H σ)) :
    (∀ s, 0 ≤ s → dev f s₀ H s ∈ range (dev g s₀' H) → pt (dev f s₀ H s) ∈ L.trace) ∧
    ∀ s s', 0 ≤ s → s < s' → dev f s₀ H s ∈ range (dev g s₀' H) → dev f s₀ H s' ∈ range (dev g s₀' H) →
      L.firstTime {pt (dev f s₀ H s)} < L.firstTime {pt (dev f s₀ H s')} := by
  obtain ⟨hp, hc, hi, h0, hin⟩ := S.path hL
  have T := S.two
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have e1 : L.finish = pt (dev f s₀ H σ) → value (L.run 1) = dev f s₀ H σ := fun h => by
    rw [show L.run 1 = _ from h]; rfl
  have hmid := mid_of_lane S.frame.X S.off S.off' hc hi h0 hin (hend.symm.imp (fun h => by rw [e1 h]; exact ⟨⟨σ, rfl⟩, T.meet⟩)
    fun h => ⟨fun t ht => (S.capf t ht).trans_lt h, fun t ht => (S.capg t ht).trans_lt h⟩)
  have h0' : value (L.run 0) = dev f s₀ H 0 := by rw [h0, dev_left le_rfl]; simp
  have back : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, value (L.run u) = dev f s₀ H s → L.run u = pt (dev f s₀ H s) := fun u hu s h => by rw [hp u hu, h]
  have hit : ∀ s, 0 ≤ s → dev f s₀ H s ∈ range (dev g s₀' H) → pt (dev f s₀ H s) ∈ L.trace := by
    intro s hs hsK
    obtain ⟨u, hu, hu'⟩ : ∃ u ∈ Icc (0 : ℝ) 1, value (L.run u) = dev f s₀ H s := by
      rcases hend with h | h
      · refine pass_far T.pF T.pK T.below zero_le_one hc h0' hmid T.neg (fun t ht => ?_) T.ρ0 T.cap h hs hsK
        rw [← T.same t ht.le]; exact T.neg t ht
      · exact pass_line T.pF T.pK T.below zero_le_one hc h0' hmid hs (T.last s hsK) hsK (e1 h)
    exact ⟨u, hu, back u hu s hu'⟩
  refine ⟨hit, fun s s' hs hss hsK hsK' => ?_⟩
  obtain ⟨v1, v2⟩ := N17_2Step.firstTime_spec (hit s' (hs.trans hss.le) hsK')
  have hsub : Icc 0 (L.firstTime {pt (dev f s₀ H s')}) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right v1.2
  obtain ⟨u, hu, hu'⟩ := pass_line T.pF T.pK T.below v1.1 (hc.mono hsub) h0' (fun t ht => hmid t (hsub ht)) hs hss.le hsK
    (show value (L.run _) = dev f s₀ H s' by rw [v2]; rfl)
  have h1 : L.firstTime {pt (dev f s₀ H s)} = u := by rw [← back u (hsub hu) s hu']; exact first_eq hL.1 (hsub hu)
  rw [h1]
  refine lt_of_le_of_ne hu.2 fun h => hss.ne (T.pF.inj ?_)
  rw [← hu', h, v2]; rfl

/-- **The disks are visited one after the other.** -/
theorem passes (hL : Walk I A second L) (hend : ρ < (value (L.run 1)).re ∨ L.finish = pt (dev f s₀ H σ)) {D₀ : Chamber}
    (hD₀ : IsLast I A second D₀) : D₀.enter ∈ L.trace ∧
      (∀ D ∈ complete I A second, D.enter ∈ L.trace ∧ D.leave ∈ L.trace ∧ D.first L < D.last L ∧ D.last L ≤ D₀.first L) ∧
      ∀ D ∈ complete I A second, ∀ C ∈ complete I A second, D ≠ C → D.prior C L ∨ C.prior D L := by
  obtain ⟨hit, ord⟩ := S.visit hL hend
  have T := S.two
  have le : ∀ s s', 0 ≤ s → s ≤ s' → dev f s₀ H s ∈ range (dev g s₀' H) → dev f s₀ H s' ∈ range (dev g s₀' H) →
      L.firstTime {pt (dev f s₀ H s)} ≤ L.firstTime {pt (dev f s₀ H s')} := fun s s' h1 h2 h3 h4 => by
    rcases h2.eq_or_lt with rfl | h2
    · exact le_rfl
    · exact (ord s s' h1 h2 h3 h4).le
  obtain ⟨e0, -, -⟩ := S.last_spec hD₀
  refine ⟨e0 ▸ hit σ T.pos T.meet, fun D hD => ?_, fun D hD C hC hne => ?_⟩
  · obtain ⟨s, s', W, hR, -, d1, d2⟩ := S.complete_spec hD
    have R := T.room_facts hR
    unfold Chamber.first Chamber.last
    rw [d1, d2, e0]
    exact ⟨hit s R.pos R.fst, hit s' (R.pos.trans R.lt.le) R.snd, ord s s' R.pos R.lt R.fst R.snd,
      le s' σ (R.pos.trans R.lt.le) (T.last s' R.snd) R.snd T.meet⟩
  · obtain ⟨s, s', W, hR, d0, d1, d2⟩ := S.complete_spec hD
    obtain ⟨r, r', V, hQ, c0, c1, c2⟩ := S.complete_spec hC
    have R := T.room_facts hR
    have Q := T.room_facts hQ
    unfold Chamber.prior Chamber.first Chamber.last
    rw [d1, d2, c1, c2]
    rcases lt_trichotomy s r with h | h | h
    · exact Or.inl (le s' r (R.pos.trans R.lt.le) (not_lt.1 fun h' => R.free r ⟨h, h'⟩ Q.fst) R.snd Q.fst)
    · subst h
      have h2 : s' = r' := le_antisymm (not_lt.1 fun h' => R.free r' ⟨Q.lt, h'⟩ Q.snd) (not_lt.1 fun h' => Q.free s' ⟨R.lt, h'⟩ R.snd)
      subst h2
      have h3 := Two.room_eq T.pK hR hQ
      refine absurd ?_ hne
      obtain ⟨U, x, y⟩ := D
      obtain ⟨U', x', y'⟩ := C
      simp only at d0 d1 d2 c0 c1 c2
      rw [d0, d1, d2, c0, c1, c2, h3]
    · exact Or.inr (le r' s (Q.pos.trans Q.lt.le) (not_lt.1 fun h' => Q.free s ⟨h, h'⟩ R.fst) Q.snd R.fst)

/-- Each point of a walk is a contact or in the piece of a complete disk. -/
theorem trace_sub (hL : Walk I A second L) (hN : Walk I A second N) (eL : L.finish = pt (dev f s₀ H σ)) (eN : N.finish = pt (dev f s₀ H σ))
    (h : ∀ D ∈ complete I A second, D.piece L = D.piece N) : L.trace ⊆ N.trace := by
  obtain ⟨hp, hc, hi, h0, -⟩ := S.path hL
  obtain ⟨hitN, -⟩ := S.visit hN (Or.inr eN)
  obtain ⟨hit, ord⟩ := S.visit hL (Or.inr eL)
  have T := S.two
  set F := dev f s₀ H
  set K := dev g s₀' H
  rintro _ ⟨t, ht, rfl⟩
  set Z : Set ℝ := Icc (0 : ℝ) 1 ∩ (fun t => value (L.run t)) ⁻¹' (range F ∩ range K) with hZ
  have hZc : IsClosed Z := hc.preimage_isClosed_of_isClosed isClosed_Icc ((closed_line T.pF).inter (closed_line T.pK))
  -- the contact at such a time
  have at_ : ∀ x ∈ Z, ∃ s, 0 ≤ s ∧ F s ∈ range K ∧ L.run x = pt (F s) ∧ L.firstTime {pt (F s)} = x := by
    rintro x ⟨hx, ⟨s, hs⟩, hK⟩
    have hs : F s = value (L.run x) := hs
    have hr : L.run x = pt (F s) := by rw [hp x hx, hs]
    refine ⟨s, ?_, by rw [hs]; exact hK, hr, by rw [← hr]; exact first_eq hL.1 hx⟩
    by_contra h1
    have h2 := T.neg s (not_le.1 h1)
    rw [hs] at h2
    exact absurd ((S.path hL).2.2.2.2 x hx).2 (not_le.2 h2)
  have mem : ∀ s, 0 ≤ s → F s ∈ range K → L.firstTime {pt (F s)} ∈ Z := fun s hs hsK => by
    obtain ⟨h1, h2⟩ := N17_2Step.firstTime_spec (hit s hs hsK)
    have h3 : value (L.run (L.firstTime {pt (F s)})) = F s := by rw [h2]; rfl
    exact ⟨h1, by rw [mem_preimage, h3]; exact ⟨⟨s, rfl⟩, hsK⟩⟩
  by_cases htZ : t ∈ Z
  · obtain ⟨s, hs, hsK, hr, -⟩ := at_ t htZ
    rw [hr]; exact hitN s hs hsK
  have z0 : (0 : ℝ) ∈ Z := by
    have h1 : F 0 = value (L.run 0) := by rw [h0]; show dev f s₀ H 0 = _; rw [dev_left le_rfl]; simp
    exact ⟨⟨le_rfl, zero_le_one⟩, ⟨0, h1⟩, ⟨0, (T.same 0 le_rfl).symm.trans h1⟩⟩
  have z1 : (1 : ℝ) ∈ Z := by
    have h1 : value (L.run 1) = F σ := by rw [show L.run 1 = _ from eL]; rfl
    exact ⟨⟨zero_le_one, le_rfl⟩, by rw [mem_preimage, h1]; exact ⟨⟨σ, rfl⟩, T.meet⟩⟩
  have b1 : BddAbove (Z ∩ Iic t) := ⟨t, fun x hx => hx.2⟩
  have b2 : BddBelow (Z ∩ Ici t) := ⟨t, fun x hx => hx.2⟩
  have u := (hZc.inter isClosed_Iic).csSup_mem ⟨0, z0, ht.1⟩ b1
  have v := (hZc.inter isClosed_Ici).csInf_mem ⟨1, z1, ht.2⟩ b2
  have hu : ∀ x ∈ Z ∩ Iic t, x ≤ sSup (Z ∩ Iic t) := fun x hx => le_csSup b1 hx
  have hv : ∀ x ∈ Z ∩ Ici t, sInf (Z ∩ Ici t) ≤ x := fun x hx => csInf_le b2 hx
  set x := sSup (Z ∩ Iic t)
  set y := sInf (Z ∩ Ici t)
  obtain ⟨a, ha, haK, -, ha'⟩ := at_ x u.1
  obtain ⟨b, hb, hbK, -, hb'⟩ := at_ y v.1
  have hxt : x < t := lt_of_le_of_ne u.2 fun h => htZ (h ▸ u.1)
  have hty : t < y := lt_of_le_of_ne v.2 fun h => htZ (h ▸ v.1)
  have hab : a < b := by
    rcases lt_trichotomy a b with h | h | h
    · exact h
    · rw [h, hb'] at ha'; linarith
    · have := ord b a hb h hbK haK; rw [ha', hb'] at this; linarith
  obtain ⟨D, hD, d1, d2⟩ := S.complete_exists ha hab haK hbK (fun c hcI hcK => by
    have hc0 := ha.trans hcI.1.le
    have o1 := ord a c ha hcI.1 haK hcK
    have o2 := ord c b hc0 hcI.2 hcK hbK
    rw [ha'] at o1
    rw [hb'] at o2
    rcases le_total (L.firstTime {pt (F c)}) t with h | h
    · exact absurd (hu _ ⟨mem c hc0 hcK, h⟩) (not_le.2 o1)
    · exact absurd (hv _ ⟨mem c hc0 hcK, h⟩) (not_le.2 o2))
  have hpart : D.piece L = L.part x y := by
    show L.part (L.firstTime {D.enter}) (L.firstTime {D.leave}) = _
    rw [d1, d2, ha', hb']
  have h1 : L.run t ∈ (D.piece N).trace := by
    rw [← h D hD, hpart, N60_4Fin.part_tr L u.1.1.1 (hxt.trans hty).le v.1.1.2]
    exact ⟨t, ⟨hxt.le, hty.le⟩, rfl⟩
  exact (between_spec (c := N) (d1 ▸ hitN a ha haK) D.leave).2 h1

/-- **A walk to the last contact is determined by its pieces.** -/
theorem determined (hL : Walk I A second L) (hN : Walk I A second N) (eL : L.finish = pt (dev f s₀ H σ)) (eN : N.finish = pt (dev f s₀ H σ))
    (h : ∀ D ∈ complete I A second, D.piece L = D.piece N) : L = N :=
  N6_4.eq_of_trace hL.1 hN.1 ((S.trace_sub hL hN eL eN h).antisymm (S.trace_sub hN hL eN eL fun D hD => (h D hD).symm))
    (hL.2.1.trans hN.2.1.symm) (eL.trans eN.symm)

end Stage

end IGBlueprint.Lib.N79_1RulPas
