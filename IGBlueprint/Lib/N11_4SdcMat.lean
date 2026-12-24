import IGBlueprint.Lib.N11_4RmtHed
import IGBlueprint.Lib.N11_4RdpKey
import IGBlueprint.Lib.N11_4SdjPcs

/-!
# Node 11.4, the carry step of the walks: matching facts

`restore3`: two simple paths with the same first and the same last piece, whose middle pieces match in `Z`, match in `Z`.
`first_match`: two first walks with the same missing ends whose records match in `Z`, match in `Z`.
`end_through`: two paths which run away from the end `e` and match there have, in the coordinates of the box, the same piece up to the level `ℓ`
(`N11_4Rmt.top_through` for both ends).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N11_4Sdc

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde
open IGBlueprint.Lib.N11_4Rdp (Mat)
open IGBlueprint.Lib.N12_2Fin (tip near_iff level_iff tip_near)
open IGBlueprint.Lib.N11_4Rdn (flip_mem)
open IGBlueprint.Lib.N11_4Sdj (oth seg_flip mem_I)

local notation "I" => unitInterval

variable {Z : Set Sph} {c c' : Curve} {a b a' b' : ℝ}

theorem ordered_refl (Z : Set Sph) (c : Curve) : OrderedMatch Z c c := ⟨OrderIso.refl _, fun _ _ => rfl⟩

/-- Pieces which match give a matching of the times. -/
theorem mat_piece (hc : c.Simple) (hc' : c'.Simple) (ha : a ∈ I) (hb : b ∈ I) (ha' : a' ∈ I) (hb' : b' ∈ I) (hab : a < b) (hab' : a' < b')
    (h : OrderedMatch Z (seg c.run a b) (seg c'.run a' b')) : Mat Z c c' a b a' b' := by
  obtain ⟨α, h1, h2, h3⟩ := along_part hc ha hb hab
  obtain ⟨α', h1', h2', h3'⟩ := along_part hc' ha' hb' hab'
  have := N11_4Rdp.Mat.of_along (Z := Z) h1 h1' h
  rwa [h2, h3, h2', h3'] at this

/-- Equal pieces match, also when they are points. -/
theorem mat_same (hc : c.Simple) (hc' : c'.Simple) (ha : a ∈ I) (hb : b ∈ I) (ha' : a' ∈ I) (hb' : b' ∈ I) (hab : a ≤ b) (hab' : a' ≤ b')
    (h : seg c.run a b = seg c'.run a' b') : Mat Z c c' a b a' b' := by
  obtain ⟨e1, e2⟩ := N11_4Sdj.seg_finish (N11_3Fin.run_cont c) (N11_3Fin.run_cont c') ha hb ha' hb' h
  rcases hab.eq_or_lt with h1 | h1
  · subst h1
    have h2 : a' = b' := hc' ha' hb' (e1.symm.trans e2)
    subst h2
    refine ⟨fun _ => a', fun s hs t ht hst => ?_, ?_, fun t ht _ => ?_⟩
    · exact absurd (hs.1.trans_lt hst) (not_lt.2 ht.2)
    · rw [Icc_self, Icc_self, image_singleton]
    · rw [Icc_self] at ht
      rw [mem_singleton_iff.1 ht]; exact e1
  · rcases hab'.eq_or_lt with h2 | h2
    · subst h2
      exact absurd (hc ha hb (e1.trans e2.symm)) h1.ne
    · refine mat_piece hc hc' ha hb ha' hb' h1 h2 ?_
      rw [h]; exact ordered_refl _ _

/-- **Two paths with the same outer pieces and matching middle pieces match.** -/
theorem restore3 (hc : c.Simple) (hc' : c'.Simple) (ha : a ∈ I) (hb : b ∈ I) (ha' : a' ∈ I) (hb' : b' ∈ I) (hab : a < b) (hab' : a' < b')
    (h0 : seg c.run 0 a = seg c'.run 0 a') (h1 : seg c.run b 1 = seg c'.run b' 1)
    (h : OrderedMatch Z (seg c.run a b) (seg c'.run a' b')) : OrderedMatch Z c c' :=
  (((mat_same hc hc' I0 ha I0 ha' ha.1 ha'.1 h0).glue ha.1 hab.le (mat_piece hc hc' ha hb ha' hb' hab hab' h)).glue hb.1 hb.2
    (mat_same hc hc' hb I1 hb' I1 hb.2 hb'.2 h1)).ordered

/-! ### The first walk -/

variable {A : Scheme} {Φ : Strand A} {y y' : Curve}

/-- **First walks with the same missing ends whose records match in `Z` match in `Z`.** -/
theorem first_match (G : N11_4Sdj.Geo Φ) (hy : y ∈ FirstTest Φ.C Φ.p Φ.L Φ.D Φ.s) (hy' : y' ∈ FirstTest Φ.C Φ.p Φ.L Φ.D Φ.s)
    (he : (read₁ (Φ.C.wCut Φ.p Φ.L Φ.D Φ.s true) y).2 = (read₁ (Φ.C.wCut Φ.p Φ.L Φ.D Φ.s true) y').2)
    (hm : OrderedMatch Z (read₁ (Φ.C.wCut Φ.p Φ.L Φ.D Φ.s true) y).1 (read₁ (Φ.C.wCut Φ.p Φ.L Φ.D Φ.s true) y').1) : OrderedMatch Z y y' := by
  have key : ∀ y ∈ FirstTest Φ.C Φ.p Φ.L Φ.D Φ.s, y.Simple ∧ ∃ a b : ℝ, a ∈ I ∧ b ∈ I ∧ a < b ∧
      (read₁ (Φ.C.wCut Φ.p Φ.L Φ.D Φ.s true) y).1 = seg y.run a b ∧
      (read₁ (Φ.C.wCut Φ.p Φ.L Φ.D Φ.s true) y).2 .bottom = seg y.run 0 a ∧
      (read₁ (Φ.C.wCut Φ.p Φ.L Φ.D Φ.s true) y).2 .top = seg y.run 1 b := by
    intro y hy
    have hs := ((N11_4Sdj.firstTest_iff y).1 hy).1
    have hbf : N11_4Sdj.Before (N11_4Sdj.fst₁ Φ) y := fun h => by cases (h : true = false)
    obtain ⟨t, w, -, h2, -⟩ := N11_4Sdj.all_times G.first hbf (show y ∈ (N11_4Sdj.fst₁ Φ).test y from hy)
    obtain ⟨r1, r2⟩ := N11_4Sdj.read_chord (Φ := N11_4Sdj.fst₁ Φ) (g := Φ.C.wCut Φ.p Φ.L Φ.D Φ.s true) (fun _ => rfl) G.first hs h2
    have dB : N11_4Sdj.dir true .bottom y.run = y.run := N11_4Sdj.dir_A true _
    have dT : N11_4Sdj.dir true .top y.run = fun u => y.run (1 - u) := N11_4Sdj.dir_B true _
    refine ⟨hs, t .bottom, 1 - t .top, (h2 .bottom).memσ, flip_mem (h2 .top).memσ, (h2 .bottom).lt, ?_, ?_, ?_⟩
    · have := r1; rw [show (N11_4Sdj.fst₁ Φ).i = true from rfl, dB] at this; exact this
    · have := r2 .bottom; rw [show (N11_4Sdj.fst₁ Φ).i = true from rfl, dB] at this; exact this
    · have := r2 .top; rw [show (N11_4Sdj.fst₁ Φ).i = true from rfl, dT, seg_flip, sub_zero] at this; exact this
  obtain ⟨hs, a, b, ha, hb, hab, e1, e2, e3⟩ := key y hy
  obtain ⟨hs', a', b', ha', hb', hab', e1', e2', e3'⟩ := key y' hy'
  rw [e1, e1'] at hm
  have h0 := e2.symm.trans ((congrFun he .bottom).trans e2')
  have h1 := congrArg Curve.rev (e3.symm.trans ((congrFun he .top).trans e3'))
  rw [seg_rev (N11_3Fin.run_cont y) I1 hb, seg_rev (N11_3Fin.run_cont y') I1 hb'] at h1
  exact restore3 hs hs' ha hb ha' hb' hab hab' h0 h1 hm

/-! ### The key -/

theorem sign_oth (e : End) : (oth e).sign = -e.sign := by
  cases e
  · show (1 : ℝ) = -(-1); norm_num
  · rfl

/-- The sphere is the neighbourhoods of the two ends and the level between them. -/
theorem near_cover (e : End) (ℓ : ℝ) (z : Sph) : z ∈ e.near ℓ ∨ z ∈ (oth e).near (-ℓ) ∨ z ∈ extendedLevel e ℓ := by
  have t : ∀ z : Sph, z = pt 0 ∨ z = pole → z = tip e ∨ z = tip (oth e) := fun z h => by
    cases e
    · exact h
    · exact h.symm
  by_cases h0 : z = pt 0 ∨ z = pole
  · rcases t z h0 with h | h
    · exact Or.inl (near_iff.2 (Or.inl h))
    · exact Or.inr (Or.inl (near_iff.2 (Or.inl h)))
  · push Not at h0
    rcases lt_trichotomy ℓ (e.sign * level z) with h | h | h
    · exact Or.inl (near_iff.2 (Or.inr ⟨h0.1, h0.2, h⟩))
    · exact Or.inr (Or.inr (level_iff.2 ⟨h0.1, h0.2, h.symm⟩))
    · refine Or.inr (Or.inl (near_iff.2 (Or.inr ⟨h0.1, h0.2, ?_⟩)))
      rw [sign_oth]; linarith

theorem near_apart (e : End) (ℓ : ℝ) : Disjoint (e.near ℓ) ((oth e).near (-ℓ)) := by
  cases e
  · exact N12_2Fin.near_disj (by linarith)
  · exact (N12_2Fin.near_disj (by linarith)).symm

/-- **Paths away from the end `e` which match there have the same piece up to the level `ℓ` of the box.** -/
theorem end_through {e : End} {h r ℓ : ℝ} (hr : r < h + ℓ) {a a' : Curve} (hm : OrderedMatch (e.near r) a a')
    (s : dilation (Real.exp (-(e.sign * h))) (a.run 0) ∈ e.near ℓ) (s' : dilation (Real.exp (-(e.sign * h))) (a'.run 0) ∈ e.near ℓ)
    (f : dilation (Real.exp (-(e.sign * h))) (a.run 1) ∈ (oth e).near (-ℓ))
    (f' : dilation (Real.exp (-(e.sign * h))) (a'.run 1) ∈ (oth e).near (-ℓ)) :
    (zoomEnd e h a).through (extendedLevel e ℓ) = (zoomEnd e h a').through (extendedLevel e ℓ) := by
  set δ : SphereMap := dilation (Real.exp (-(e.sign * h))) with hδ
  have δc : Continuous δ := N17_2Rev.continuous_dilation (Real.exp_pos _)
  have up : ∀ a : Curve, δ (a.run 0) ∈ e.near ℓ → ∀ t ∈ I, (∀ s ∈ I, s < t → δ (a.run s) ∉ extendedLevel e ℓ) →
      δ (a.run t) ∉ (oth e).near (-ℓ) := by
    intro a ha t ht hs hh
    have hP : IsPreconnected ((fun s => δ (a.run s)) '' Icc 0 t) :=
      isPreconnected_Icc.image _ ((δc.comp_continuousOn (N11_3Fin.run_cont a)).mono (Icc_subset_Icc_right ht.2))
    have hcov : (fun s => δ (a.run s)) '' Icc 0 t ⊆ e.near ℓ ∪ (oth e).near (-ℓ) := by
      rintro _ ⟨s, hs', rfl⟩
      rcases hs'.2.lt_or_eq with h1 | rfl
      · rcases near_cover e ℓ (δ (a.run s)) with h2 | h2 | h2
        · exact Or.inl h2
        · exact Or.inr h2
        · exact absurd h2 (hs s ⟨hs'.1, hs'.2.trans ht.2⟩ h1)
      · exact Or.inr hh
    obtain ⟨z, -, h1, h2⟩ := hP _ _ (N10_9Fin.isOpen_near _ _) (N10_9Fin.isOpen_near _ _) hcov
      ⟨_, mem_image_of_mem _ ⟨le_rfl, ht.1⟩, ha⟩ ⟨_, mem_image_of_mem _ ⟨ht.1, le_rfl⟩, hh⟩
    exact disjoint_left.1 (near_apart e ℓ) h1 h2
  have inZ : ∀ a : Curve, δ (a.run 0) ∈ e.near ℓ → ∀ t ∈ I, (∀ s ∈ I, s < t → δ (a.run s) ∉ extendedLevel e ℓ) → a.run t ∈ e.near r := by
    intro a ha t ht hs
    have h1 : δ (a.run t) ∈ e.near (r - h) := by
      rcases near_cover e ℓ (δ (a.run t)) with h2 | h2 | h2
      · exact N10_9Fin.near_mono (by linarith) h2
      · exact absurd h2 (up a ha t ht hs)
      · exact N12_2Fin.level_near (by linarith) h2
    have h3 := (N11_4.zoom_mem_near e h (r - h) _).1 h1
    rwa [add_sub_cancel] at h3
  have hits : ∀ a : Curve, δ (a.run 0) ∈ e.near ℓ → δ (a.run 1) ∈ (oth e).near (-ℓ) → ∃ t ∈ I, δ (a.run t) ∈ extendedLevel e ℓ := by
    intro a ha hb
    by_contra hn
    push Not at hn
    exact up a ha 1 I1 (fun s hs _ => hn s hs) hb
  exact N11_4Rdp.through_match δc (N11_4Sdj.level_closed e ℓ) hm (hits a s f) (hits a' s' f') (inZ a s) (inZ a' s')

end IGBlueprint.Lib.N11_4Sdc
