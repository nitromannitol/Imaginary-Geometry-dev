import IGBlueprint.Lib.N78_MwaCrv

/-!
# Node 78.1, `GlueStep`: the glued curve is a partner of the held line

`Glued`: the path of `exists_path`. `Glued.partner`: its curve satisfies all conditions of `Partner`: order, no common arc with a neighbour, first
time on the outer edge, starts and left edge.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Mwa
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib
open IGBlueprint.Lib.N78_Mok
open IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1RulHld IGBlueprint.Lib.N79_1RulPas
open IGBlueprint.Lib.N79_1RulMov (i0 i1)
open IGBlueprint.Lib.N79_1Cross (ext)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below Gap)

attribute [-instance] IGBlueprint.curveTopology

/-- The path through the pieces. -/
structure Glued (I : AnnularCut) (A : Curve) (s : Bool) (F K : ℝ → ℂ) (σ : ℝ) (c : full I A s → Curve) (r : Curve) (β : ℝ → Sph) : Prop where
  at_ : ∀ t ∈ Icc 0 σ, F t ∈ range K → β t = pt (F t)
  piece : ∀ D : full I A s, ∃ a b, Span F K σ D.1 a b ∧ ∀ t ∈ Icc a b, β t = (c D).run ((t - a) / (b - a))
  rest : ∀ t ∈ Icc σ (σ + 1), β t = r.run (t - σ)
  cov : ∀ t ∈ Icc 0 σ, F t ∈ range K ∨ ∃ (D : full I A s) (a b : ℝ), Span F K σ D.1 a b ∧ t ∈ Ioo a b ∧
    ∀ t ∈ Icc a b, β t = (c D).run ((t - a) / (b - a))

variable {I : AnnularCut} {A X B : Curve} {s : Bool} {f g : ℝ → ℂ} {e e' s₀ s₀' H Y Y' ρ σ : ℝ} {D₀ : Chamber}
  {c : full I A s → Curve} {r : Curve} {β : ℝ → Sph} {τ : ℝ → ℝ}

/-- The closure of a chamber, read in the plane. -/
theorem chamber_pt (S : N79_1RulPas.Stage I A s f g e e' s₀ s₀' H Y Y' ρ σ) {D : Chamber}
    (hD : D ∈ full I A s ∨ D ∈ I.disks A s ∧ (closure D.U ∩ I.oneEdge).Nonempty) {x : Sph} (hx : x ∈ closure D.U) :
    x ∈ closure I.strip ∧ ∃ z ∈ closure (Gap (lo A s) (hi A s)), x = pt z := by
  have hd : D ∈ I.disks A s := hD.elim (fun h => h.1) fun h => h.1
  have hb : ∃ W : Set ℂ, D.U = pt '' W ∧ Bornology.IsBounded W := by
    rcases hD with h | h
    · obtain ⟨a, b, W, hR, hW, -, -⟩ := S.complete_spec h
      exact ⟨W, hW, room_bounded S.two hR⟩
    · obtain ⟨U, hU, -, -, -, hUb, -, -⟩ := last_region S h.1 h.2
      exact ⟨U, hU, hUb⟩
  have hd' := hd
  rw [S.disks] at hd'
  obtain ⟨⟨x₀, -, hU⟩, -, -, -, -⟩ := hd'
  have h1 : D.U ⊆ I.strip := by rw [hU]; exact (connectedComponentIn_subset _ _).trans sdiff_subset
  have h2 : D.U ⊆ pt '' I.gap A s := hd.2.2.1
  obtain ⟨W, hW, hWb⟩ := hb
  obtain ⟨z, -, hz⟩ := image_closure hWb (hW ▸ hx)
  refine ⟨closure_mono h1 hx, z, closure_pt.1 ?_, hz.symm⟩
  rw [hz, ← gap_eq]
  exact closure_mono h2 hx

namespace Glued

variable (hI : I.marked) (hs : I.separated) (o : I.ordered (if s then (A, X) else (X, A)))
  (S : N79_1RulPas.Stage I A s f g e e' s₀ s₀' H Y Y' ρ σ) (hD₀ : D₀ ∈ I.disks A s) (hE : (closure D₀.U ∩ I.oneEdge).Nonempty)
  (hc : ∀ D, GoodPiece I s D.1 (c D)) (hr : GoodRest I A s D₀ r) (Q : Glued I A s (dev f s₀ H) (dev g s₀' H) σ c r β)
  (R : Runs B β (σ + 1) τ)
include hI hs o S hD₀ hE hc hr Q R

omit hI hs o S hD₀ hE hc hr R in
/-- The three kinds of times. -/
theorem kinds {t : ℝ} (ht : t ∈ Icc 0 (σ + 1)) :
    (t ≤ σ ∧ dev f s₀ H t ∈ range (dev g s₀' H) ∧ β t = pt (dev f s₀ H t)) ∨ (∃ D : full I A s, ∃ x ∈ Ioo (0 : ℝ) 1, β t = (c D).run x) ∨
      (σ < t ∧ β t = r.run (t - σ)) := by
  rcases le_or_gt t σ with h | h
  · rcases Q.cov t ⟨ht.1, h⟩ with h1 | ⟨D, a, b, hab, h1, h2⟩
    · exact Or.inl ⟨h, h1, Q.at_ t ⟨ht.1, h⟩ h1⟩
    · have hd : 0 < b - a := by linarith [hab.lt]
      exact Or.inr (Or.inl ⟨D, _, ⟨div_pos (by linarith [h1.1]) hd, (div_lt_one hd).2 (by linarith [h1.2])⟩, h2 t ⟨h1.1.le, h1.2.le⟩⟩)
  · exact Or.inr (Or.inr ⟨h, Q.rest t ⟨h.le, ht.2⟩⟩)

omit hs hD₀ hE hc hr Q R in
theorem contact_X {t : ℝ} (h0 : 0 ≤ t) (h : dev f s₀ H t ∈ range (dev g s₀' H)) :
    pt (dev f s₀ H t) ∈ X.trace ∧ dev f s₀ H t ∈ range (ext X) ∧ (dev f s₀ H t).re ≤ ρ := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have pA := (held_arm hI o).2.2.2.2.2.proper
  have hX := partner_of hI o
  have h1 := (hX.visit hm pA (moving_pole o) S).1 t h0 h
  obtain ⟨u, hu⟩ := h
  exact ⟨h1, (hX.arm hm (moving_pole o)).range_iff.2 (Or.inr (Or.inl h1)), (S.two.cap t u h0 hu.symm).1 t ⟨h0, le_rfl⟩⟩

omit hs R in
/-- A point of the curve is on `X` or in the closed gap. -/
theorem point {t : ℝ} (ht : t ∈ Icc 0 (σ + 1)) :
    β t ∈ closure I.strip ∧ ∃ z, β t = pt z ∧ (z ∈ range (ext X) ∨ z ∈ closure (Gap (lo A s) (hi A s))) := by
  rcases Q.kinds ht with ⟨h, h1, h2⟩ | ⟨D, x, hx, h2⟩ | ⟨h, h2⟩
  · obtain ⟨c1, c2, -⟩ := contact_X hI o S ht.1 h1
    rw [h2]
    exact ⟨(partner_of hI o).strip c1, _, rfl, Or.inl c2⟩
  · obtain ⟨c1, z, hz, c2⟩ := chamber_pt S (Or.inl D.2) ((hc D).1.inside ⟨x, ⟨hx.1.le, hx.2.le⟩, rfl⟩)
    rw [h2]
    exact ⟨c1, z, c2, Or.inr hz⟩
  · obtain ⟨c1, z, hz, c2⟩ := chamber_pt S (Or.inr ⟨hD₀, hE⟩) (hr.1.inside ⟨t - σ, ⟨by linarith, by linarith [ht.2]⟩, rfl⟩)
    rw [h2]
    exact ⟨c1, z, c2, Or.inr hz⟩

omit hs in
theorem basics : B.Simple ∧ B.start = I.start s ∧ B.finish = r.finish ∧ B.trace ⊆ closure I.strip ∧ pole ∉ B.trace ∧ B.firstTime I.oneEdge = 1 := by
  have T := S.two
  have hσ := T.pos
  refine ⟨R.simple, ?_, ?_, ?_, ?_, ?_⟩
  · show B.run 0 = _
    rw [← R.zero, R.run 0 ⟨le_rfl, by linarith⟩, Q.at_ 0 ⟨le_rfl, hσ⟩ ⟨0, (T.same 0 le_rfl).symm⟩, S.start, dev_left le_rfl]
    simp
  · show B.run 1 = _
    rw [← R.top, R.run _ ⟨by linarith, le_rfl⟩, Q.rest _ ⟨by linarith, le_rfl⟩, add_sub_cancel_left]; rfl
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨t, ht, rfl⟩ := R.surj hu
    rw [R.run t ht]; exact (Q.point hI o S hD₀ hE hc hr ht).1
  · rintro ⟨u, hu, h⟩
    obtain ⟨t, ht, rfl⟩ := R.surj hu
    obtain ⟨-, z, hz, -⟩ := Q.point hI o S hD₀ hE hc hr ht
    rw [R.run t ht, hz] at h
    exact OnePoint.coe_ne_infty z h
  · refine le_antisymm (N2_9.firstTime_le_one B _) (le_csInf ⟨1, mem_insert _ _⟩ ?_)
    rintro u (rfl | ⟨hu, h⟩)
    · exact le_rfl
    obtain ⟨t, ht, rfl⟩ := R.surj hu
    rw [R.run t ht] at h
    rcases Q.kinds ht with ⟨h0, h1, h2⟩ | ⟨D, x, hx, h2⟩ | ⟨h0, h2⟩ <;> rw [h2] at h
    · obtain ⟨-, -, h3⟩ := contact_X hI o S ht.1 h1
      obtain ⟨w, hw, hw'⟩ := h
      have hw : w.re = I.modulus := hw
      rw [pt_emb.injective hw'] at hw
      linarith [T.ρM]
    · exact absurd h (disjoint_left.1 D.2.2 ((hc D).1.inside ⟨x, ⟨hx.1.le, hx.2.le⟩, rfl⟩))
    · have h3 := N15_3G1Cut.firstTime_le (c := r) (⟨by linarith, by linarith [ht.2]⟩ : t - σ ∈ unitInterval) h
      rw [hr.2.2.1] at h3
      have : t = σ + 1 := le_antisymm ht.2 (by linarith)
      rw [this, R.top]

theorem starts : (∀ j : ℤ, ∀ e : Bool, pt (deck j (value (I.start e))) ∉ B.openTrace) ∧
    (s = false → Disjoint (B.trace \ {B.start}) (pt '' ((fun y : ℝ => y * Complex.I) '' Icc (I.force - fullTurn) I.force))) := by
  have T := S.two
  have hX := partner_of hI o
  obtain ⟨-, b2, -, -, -, -⟩ := Q.basics hI o S hD₀ hE hc hr R
  have F0 : pt (dev f s₀ H 0) = I.start s := by rw [S.start, dev_left le_rfl]; simp
  constructor
  · rintro j e ⟨u, hu, h⟩
    obtain ⟨t, ht, rfl⟩ := R.surj (⟨hu.1.le, hu.2.le⟩ : u ∈ Icc (0 : ℝ) 1)
    have t0 : 0 < t := lt_of_le_of_ne ht.1 fun h => by rw [← h, R.zero] at hu; exact lt_irrefl _ hu.1
    have t1 : t < σ + 1 := lt_of_le_of_ne ht.2 fun h => by rw [h, R.top] at hu; exact lt_irrefl _ hu.2
    rw [R.run t ht] at h
    rcases Q.kinds ht with ⟨h0, h1, h2⟩ | ⟨D, x, hx, h2⟩ | ⟨h0, h2⟩ <;> rw [h2] at h
    · obtain ⟨⟨v, hv, hv'⟩, -, h3⟩ := contact_X hI o S ht.1 h1
      refine hX.off j e ⟨v, ⟨lt_of_le_of_ne hv.1 fun h4 => ?_, lt_of_le_of_ne hv.2 fun h4 => ?_⟩, hv'.trans h⟩
      · rw [← h4, show X.run 0 = _ from hX.start, ← F0] at hv'
        exact t0.ne (T.pF.inj (pt_emb.injective hv'))
      · obtain ⟨w, hw, hw'⟩ := hX.finish
        have hw : w.re = I.modulus := hw
        rw [h4, show X.run 1 = _ from hw'.symm] at hv'
        rw [pt_emb.injective hv'] at hw
        linarith [T.ρM]
    · exact (hc D).1.off j e ⟨x, hx, h⟩
    · exact hr.1.off j e ⟨t - σ, ⟨by linarith, by linarith⟩, h⟩
  · intro hsf
    refine disjoint_left.2 ?_
    rintro _ ⟨⟨u, hu, rfl⟩, hne⟩ h
    obtain ⟨t, ht, rfl⟩ := R.surj hu
    rw [b2] at hne
    rw [R.run t ht] at hne h
    rcases Q.kinds ht with ⟨h0, h1, h2⟩ | ⟨D, x, hx, h2⟩ | ⟨h0, h2⟩ <;> rw [h2] at h hne
    · obtain ⟨h3, -, -⟩ := contact_X hI o S ht.1 h1
      exact disjoint_left.1 (hX.base hsf) ⟨h3, by rw [hX.start]; exact hne⟩ h
    · exact disjoint_left.1 ((hc D).1.base hsf) ⟨⟨x, ⟨hx.1.le, hx.2.le⟩, rfl⟩, by rw [hsf] at hne; exact hne⟩ h
    · exact disjoint_left.1 (hr.1.base hsf) ⟨⟨t - σ, ⟨by linarith, by linarith [ht.2]⟩, rfl⟩, by rw [hsf] at hne; exact hne⟩ h

/-- **No common arc with a line off the gap.** -/
theorem no_arc {L : ℝ → ℂ} (nX : ∀ u v : ℝ, u < v → ¬ ext X '' Icc u v ⊆ range L) (ray : ∀ t, 1 ≤ t → ext B t ∉ range L)
    (dis : Disjoint (Gap (lo A s) (hi A s)) (range L)) : ∀ u v : ℝ, u < v → ¬ ext B '' Icc u v ⊆ range L := by
  have T := S.two
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := Q.basics hI o S hD₀ hE hc hr R
  have aB := partner_arm hm b1 b2 (b3 ▸ hr.2.1) b4 b6 b5
  have aX := (partner_of hI o).arm hm (moving_pole o)
  intro u v huv hsub
  rcases lt_or_ge u 0 with hu | hu
  · refine nX u (min v 0) (lt_min huv hu) ?_
    rintro _ ⟨t, ht, rfl⟩
    have t0 : t ≤ 0 := ht.2.trans (min_le_right _ _)
    rw [aX.ext_left t0, ← aB.ext_left t0]
    exact hsub ⟨t, ⟨ht.1, ht.2.trans (min_le_left _ _)⟩, rfl⟩
  rcases lt_or_ge 1 v with hv | hv
  · exact ray v hv.le (hsub ⟨v, ⟨huv.le, le_rfl⟩, rfl⟩)
  obtain ⟨a, ha, rfl⟩ := R.surj (⟨hu, huv.le.trans hv⟩ : u ∈ Icc (0 : ℝ) 1)
  obtain ⟨b, hb, rfl⟩ := R.surj (⟨hu.trans huv.le, hv⟩ : v ∈ Icc (0 : ℝ) 1)
  have hab : a < b := (R.mono.lt_iff_lt ha hb).1 huv
  have hit : ∀ t ∈ Icc a b, ∃ w ∈ range L, β t = pt w := fun t ht => by
    have ht' : t ∈ Icc 0 (σ + 1) := ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩
    have h1 := R.maps ht'
    refine ⟨_, hsub ⟨τ t, ⟨(R.mono.le_iff_le ha ht').2 ht.1, (R.mono.le_iff_le ht' hb).2 ht.2⟩, rfl⟩, ?_⟩
    rw [Arm.ext_mid h1, ← aB.run_pt h1, R.run t ht']
  have bad : ∀ {D : Chamber} {c' : Curve} {x y : ℝ}, D ∈ I.disks A s → Inner I s D c' → 0 ≤ x → x < y → y ≤ 1 →
      ¬ ∀ z ∈ Ioo x y, ∃ w ∈ range L, c'.run z = pt w := fun {D c' x y} hD hi h0 hxy h1 h => by
    obtain ⟨z, hz, hzU⟩ := hi.dense x y h0 hxy h1
    obtain ⟨w, hw, hw'⟩ := h z hz
    obtain ⟨w', h2, h3⟩ := hD.2.2.1 hzU
    rw [gap_eq] at h2
    rw [← h3] at hw'
    rw [pt_emb.injective hw'] at h2
    exact disjoint_left.1 dis h2 hw
  rcases lt_or_ge σ b with hbσ | hbσ
  · refine bad hD₀ hr.1 (x := max a σ - σ) (y := b - σ) (by linarith [le_max_right a σ]) (by linarith [max_lt hab hbσ]) (by linarith [hb.2]) ?_
    intro z hz
    obtain ⟨w, hw, h1⟩ := hit (z + σ) ⟨by linarith [hz.1, le_max_left a σ], by linarith [hz.2]⟩
    rw [Q.rest _ ⟨by linarith [hz.1, le_max_right a σ], by linarith [hz.2, hb.2]⟩, add_sub_cancel_right] at h1
    exact ⟨w, hw, h1⟩
  by_cases hall : ∀ t ∈ Ioo a b, dev f s₀ H t ∈ range (dev g s₀' H)
  · obtain ⟨a', h1, h2⟩ := exists_between hab
    obtain ⟨b', h3, h4⟩ := exists_between h2
    have hF : ∀ t ∈ Icc a' b', dev f s₀ H t ∈ range (ext X) ∧ dev f s₀ H t ∈ range L := fun t ht => by
      have ht0 : 0 ≤ t := by linarith [ha.1, ht.1]
      have hK := hall t ⟨h1.trans_le ht.1, ht.2.trans_lt h4⟩
      refine ⟨(contact_X hI o S ht0 hK).2.1, ?_⟩
      obtain ⟨w, hw, h5⟩ := hit t ⟨h1.le.trans ht.1, ht.2.trans h4.le⟩
      rw [Q.at_ t ⟨ht0, by linarith [ht.2]⟩ hK] at h5
      rwa [pt_emb.injective h5]
    obtain ⟨x, y, hxy, h5⟩ := arc_symm aX.proper T.pF h3 (by rintro _ ⟨t, ht, rfl⟩; exact (hF t ht).1)
    refine nX x y hxy (h5.trans ?_)
    rintro _ ⟨t, ht, rfl⟩; exact (hF t ht).2
  · push Not at hall
    obtain ⟨t, ht, htK⟩ := hall
    obtain ⟨D, a', b', hsp, ht', hβ⟩ := (Q.cov t ⟨ha.1.trans ht.1.le, ht.2.le.trans hbσ⟩).resolve_left htK
    have hd : 0 < b' - a' := by linarith [hsp.lt]
    refine bad D.2.1 (hc D).1 (x := (max a a' - a') / (b' - a')) (y := (min b b' - a') / (b' - a'))
      (div_nonneg (by linarith [le_max_right a a']) hd.le)
      (div_lt_div_of_pos_right (by linarith [max_lt ht.1 ht'.1, lt_min ht.2 ht'.2]) hd) ((div_le_one hd).2 (by linarith [min_le_right b b'])) ?_
    intro z hz
    have z1 := (div_lt_iff₀ hd).1 hz.1
    have z2 := (lt_div_iff₀ hd).1 hz.2
    obtain ⟨w, hw, h1⟩ := hit (a' + z * (b' - a')) ⟨by linarith [le_max_left a a'], by linarith [min_le_left b b']⟩
    rw [hβ _ ⟨by linarith [le_max_right a a'], by linarith [min_le_right b b']⟩, add_sub_cancel_left, mul_div_cancel_right₀ _ hd.ne'] at h1
    exact ⟨w, hw, h1⟩

/-- **The glued curve is a partner of the held line.** -/
theorem partner : Partner I A s B := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hX := partner_of hI o
  have PA := (held_arm hI o).2.2.2.2.2
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := Q.basics hI o S hD₀ hE hc hr R
  obtain ⟨c1, c2⟩ := Q.starts hI hs o S hD₀ hE hc hr R
  have aB := partner_arm hm b1 b2 (b3 ▸ hr.2.1) b4 b6 b5
  have aX := hX.arm hm (moving_pole o)
  have pl := lo_proper (s := s) PA.proper
  have ph := hi_proper (s := s) PA.proper
  obtain ⟨w1, w2⟩ := wall_ends hI hs o
  have ray : ∀ j : ℤ, pt (((I.modulus : ℝ) : ℂ) + (((value A.finish).im + fullTurn * (j : ℝ) : ℝ) : ℂ) * Complex.I) ∈
      (I.pieces A s).1.trace ∪ (I.pieces A s).2.trace → ∀ t, 1 ≤ t → ext B t ∉ range (deck j ∘ ext A) := fun j hj t ht h => by
    have h1 := copy_right PA j h (by rw [aB.ext_right ht]; simp; linarith)
    rw [aB.ext_right ht] at h1
    have h2 : (value B.finish).im = (value A.finish).im + fullTurn * j := by simpa using h1
    refine hr.2.2.2 ?_
    rw [← b3, aB.finish, h2]; exact hj
  have rl := ray _ (Or.inl w1)
  have rh := ray _ (Or.inr w2)
  have rl : ∀ t, 1 ≤ t → ext B t ∉ range (lo A s) := rl
  have rh : ∀ t, 1 ≤ t → ext B t ∉ range (hi A s) := rh
  have near : ∀ t ≤ 1, ext B t ∈ range (ext X) ∨ ext B t ∈ closure (Gap (lo A s) (hi A s)) := fun t ht => by
    rcases le_total t 0 with h | h
    · left; rw [aB.ext_left h, ← aX.ext_left h]; exact ⟨t, rfl⟩
    · obtain ⟨u, hu, rfl⟩ := R.surj (⟨h, ht⟩ : t ∈ Icc (0 : ℝ) 1)
      obtain ⟨-, z, hz, h1⟩ := Q.point hI o S hD₀ hE hc hr hu
      rw [Arm.ext_mid ⟨h, ht⟩, R.run u hu, hz]; exact h1
  have cont : IsPreconnected (ext B '' Ici 1) := isPreconnected_Ici.image _ aB.proper.cont.continuousOn
  have low : range (ext B) ⊆ closure (upSet (lo A s)) := by
    have h1 : ∀ t ≤ 1, ext B t ∈ closure (upSet (lo A s)) := fun t ht => by
      rcases near t ht with ⟨u, hu⟩ | h
      · rw [← hu]; exact (N29_5Fin.mem_closure_upSet pl).2 (hX.b1.up aX.proper u)
      · exact closure_mono inter_subset_left h
    rintro _ ⟨t, rfl⟩
    rcases le_total t 1 with h | h
    · exact h1 t h
    · refine subset_closure (Root782.side_up pl cont (disjoint_left.2 ?_) (z := ext B 1) ⟨1, mem_Ici.2 le_rfl, rfl⟩ ?_ ⟨t, h, rfl⟩)
      · rintro _ ⟨u, hu, rfl⟩; exact rl u hu
      · by_contra h2
        exact rl 1 le_rfl (N29_5Fin.mem_range_of_notMem pl h2 ((N29_5Fin.mem_closure_upSet pl).1 (h1 1 le_rfl)))
  have high : range (ext B) ⊆ closure (downSet (hi A s)) := by
    have h1 : ∀ t ≤ 1, ext B t ∈ closure (downSet (hi A s)) := fun t ht => by
      rcases near t ht with ⟨u, hu⟩ | h
      · rw [← hu]; exact (N29_5Fin.mem_closure_downSet ph).2 (hX.b2.down aX.proper u)
      · exact closure_mono inter_subset_right h
    rintro _ ⟨t, rfl⟩
    rcases le_total t 1 with h | h
    · exact h1 t h
    · refine subset_closure (Root782.side_down ph cont (disjoint_left.2 ?_) (z := ext B 1) ⟨1, mem_Ici.2 le_rfl, rfl⟩ ?_ ⟨t, h, rfl⟩)
      · rintro _ ⟨u, hu, rfl⟩; exact rh u hu
      · by_contra h2
        exact rh 1 le_rfl (N29_5Fin.mem_range_of_notMem ph ((N29_5Fin.mem_closure_downSet ph).1 (h1 1 le_rfl)) h2)
  refine ⟨b1, b2, b3 ▸ hr.2.1, b4, b6, c1, c2, N29_5Fin.below_of_up pl aB.proper low, N29_5Fin.below_of_down aB.proper ph high,
    Q.no_arc hI hs o S hD₀ hE hc hr R hX.n1 rl ?_, Q.no_arc hI hs o S hD₀ hE hc hr R hX.n2 rh ?_⟩
  · refine disjoint_left.2 ?_
    rintro _ h ⟨t, rfl⟩; exact (N29_5Fin.range_notMem_sides pl t).1 h.1
  · refine disjoint_left.2 ?_
    rintro _ h ⟨t, rfl⟩; exact (N29_5Fin.range_notMem_sides ph t).2 h.2

end Glued

end IGBlueprint.Lib.N78_Mwa
