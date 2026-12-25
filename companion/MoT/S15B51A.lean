import MoT.S13C1
import MoT.S15O1C
import MoT.Anc11Def
import MoT.Anc15Def
import MoT.SrfOpen

/-!
# Piece 15.B51: each ambient bead goes into one target disk (`21-thin` 321-345)

15.B2 is not needed: only the clock itself (`InterfaceClock`) is used.
A time in `(0,1)` of the chord is not on both rays, so it lies in the open inner arc of a piece on one of the two sides (`time_cover`). Hence the
target intervals cover the length interval of the bead; they are open and disjoint, and the interval is connected.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S15B51

open MoT.Anc MoT.S13C1
open IGBlueprint.Lib.N5_3Fin (Good shore shore_cases contacts)

/-- What holds for almost every chord holds for the chords in all beads of the cut wedge. -/
theorem ae_chords {γ W₁ W₂ : ℝ} (hγ : γ ∈ Ioo 0 2) (h₁ : 0 < W₁) (h₂ : 0 < W₂) {Q : Curve → Prop}
    (hQ : ∀ᵐ c ∂adjLaw (γ ^ 2) (W₁ - 2) (W₂ - 2), Q c) :
    ∀ᵐ r ∂cutWedge γ W₁ W₂, ∀ i l h c, r i = some (l, h, c) → Q (c 0) := by
  obtain ⟨G, hG, hGm, hGQ⟩ := hQ.exists_measurable_mem
  have h1 : ∀ᵐ e ∂asProb (oneCurve (adjLaw (γ ^ 2) (W₁ - 2) (W₂ - 2))), e ∈ (fun c : Fin 1 → Curve => c 0) ⁻¹' G := by
    rw [asProb_adjLaw hγ h₁ h₂]; exact S15O1.ae_oneCurve hGm hG
  exact (S15O1.ae_beads (γ := γ) (W := W₁ + W₂) (hGm.preimage (measurable_pi_apply 0)) h1).mono
    fun r hr i l h c hi => hGQ _ (hr i l h c hi)

/-- The two closed rays meet in `0` and `∞` only. -/
theorem shores_meet {z : Sph} (h1 : z ∈ shore .left) (h2 : z ∈ shore .right) : z = pole ∨ z = pt 0 := by
  rcases shore_cases h1 with h | ⟨x, hx, h⟩
  · exact Or.inl h
  rcases shore_cases h2 with h' | ⟨y, hy, h'⟩
  · exact Or.inl h'
  obtain rfl := N4_5D.realPt_inj (h.symm.trans h')
  have : x = 0 := by simp [Side.sign] at hx hy; linarith
  subst this
  exact Or.inr (by rw [h]; simp [realPt])

/-- **A time in `(0,1)` of a chord lies in the open inner arc of a piece on one of the two sides.** -/
theorem time_cover {γ : ℝ} {r : RawChain (Dec hWin 1)} {d : Side → CutData} (hd : IsCut γ r d) {i : ℕ} {l : ℝ} {h : HField}
    {c : Fin 1 → Curve} (hi : r i = some (l, h, c)) (hc : Good (c 0)) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ∃ s m x, ((d s).out m).isSome ∧ (d s).idx m = i ∧ 0 < x ∧ ((d s).piece m).u s.opp x = u := by
  have ec : (fun _ : Fin 1 => c 0) = c := funext fun j => by rw [Subsingleton.elim j 0]
  have huI : u ∈ unitInterval := ⟨hu.1.le, hu.2.le⟩
  obtain ⟨s, hs⟩ : ∃ s : Side, (c 0).run u ∉ shore s := by
    by_contra! H
    rcases shores_meet (H .left) (H .right) with e | e
    · exact hu.2.ne (hc.1 huI unitInterval.one_mem (e.trans hc.2.2.1.symm))
    · exact hu.1.ne' (hc.1 huI unitInterval.zero_mem (e.trans hc.2.1.symm))
  obtain ⟨q, hq, rfl, hqu⟩ := N5_3Fin.interval_exists hc huI (fun h' => hs h'.2)
  obtain ⟨p, hp, hpU, -, -⟩ := pocket_piece_times hc hq
  rw [ec] at hp
  obtain ⟨m, hm, hmi, hmU⟩ := (hd q.side).2.2.1 i l h c hi p hp
  obtain ⟨⟨l', g⟩, hg⟩ := Option.isSome_iff_exists.1 hm
  obtain ⟨l₂, k₂, c₂, hr, hp', -⟩ := (hd q.side).1 m l' g hg
  rw [hmi, hi] at hr
  cases hr
  rw [← ec] at hp'
  obtain ⟨q', hq', hs', hU', h1, h2⟩ := piece_pocket_times hc hp'
  obtain ⟨-, e2, e3⟩ := S12G.same_pocket hc hq hq' 
    (SetLike.coe_injective (OnePoint.coe_injective.image_injective (hpU.symm.trans (hmU.symm.trans hU'.symm))))
  have him := (hp'.2 q.side.opp).2.2.2.2.2.2.1
  obtain ⟨x, hx, e⟩ : u ∈ ((d q.side).piece m).u q.side.opp '' Ioi 0 := by
    rw [him, ← h1, ← h2, ← e2, ← e3]; exact hqu
  exact ⟨q.side, m, x, hm, hmi, hx, e⟩

/-- The inner bank of a listed piece is run at times in `(0,1)`. -/
theorem inner_time {γ : ℝ} {r : RawChain (Dec hWin 1)} {d : Side → CutData} (hd : IsCut γ r d) {s t : Side} {m : ℕ}
    (hm : ((d s).out m).isSome) {x : ℝ} (hx : 0 < x) : ((d s).piece m).u t x ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨⟨l', g⟩, hg⟩ := Option.isSome_iff_exists.1 hm
  obtain ⟨_, _, _, _, hp, _⟩ := (hd s).1 m l' g hg
  obtain ⟨h0, -, h1, -, -, him, -⟩ := (hp.2 t).2
  have h2 : ((d s).piece m).u t x ∈ Ioo _ _ := him ▸ mem_image_of_mem _ hx
  exact ⟨h0.trans_lt h2.1, h2.2.trans_le h1⟩

theorem bead_target : ∀ {γ W₁ W₂ : ℝ} (hγ : γ ∈ Ioo 0 2) (h₁ : 0 < W₁) (h₂ : 0 < W₂),
    ∀ᵐ r ∂cutWedge γ W₁ W₂, ∀ d, IsCut γ r d → ∀ ℓ, InterfaceClock γ r d ℓ →
      ∀ I a b t p G, LenRealization γ (fun s => (d s).out) I a b t p G → ∀ i, (r i).isSome → ∃ n ∈ I,
        Ioo (ℓ i 0) (ℓ i 1) ⊆ Ioo (a n) (b n) ∧ ∀ s m, ((d s).out m).isSome → (d s).idx m = i → t s m = n := by
  intro γ W₁ W₂ hγ h₁ h₂
  filter_upwards [ae_chords hγ h₁ h₂ (S12G.chord_geometry (S13F.flowing_sq hγ) (l := W₁ - 2) (r := W₂ - 2) (by linarith)
    (by linarith)).1] with r hr d hd ℓ hℓ I a b t p G hL i hi
  obtain ⟨⟨l, h, c⟩, e⟩ := Option.isSome_iff_exists.1 hi
  have hc : Good (c 0) := ⟨(hr i l h c e).simple, (hr i l h c e).chord⟩
  obtain ⟨hmono, hcont⟩ := hℓ.1 i hi
  -- the position of an inner bank point lies in its target interval and in the interval of the bead
  have pos : ∀ s m x, ((d s).out m).isSome → (d s).idx m = i → 0 < x →
      ℓ i (((d s).piece m).u s.opp x) ∈ Ioo (a (t s m)) (b (t s m)) ∩ Ioo (ℓ i 0) (ℓ i 1) := by
    intro s m x hm hmi hx
    have hu := inner_time hd hm (t := s.opp) hx
    refine ⟨?_, hmono unitInterval.zero_mem ⟨hu.1.le, hu.2.le⟩ hu.1, hmono ⟨hu.1.le, hu.2.le⟩ unitInterval.one_mem hu.2⟩
    rw [← hmi, hℓ.2 s m x hm hx]
    exact hL.arc s m x hm hx
  have cover : Ioo (ℓ i 0) (ℓ i 1) ⊆ ⋃ n : I, Ioo (a n) (b n) := by
    intro y hy
    obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc zero_le_one hcont ⟨hy.1.le, hy.2.le⟩
    have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hu.1 (by rintro rfl; exact hy.1.ne rfl),
      lt_of_le_of_ne hu.2 (by rintro rfl; exact hy.2.ne rfl)⟩
    obtain ⟨s, m, x, hm, hmi, hx, rfl⟩ := time_cover hd e hc hu'
    exact mem_iUnion.2 ⟨⟨t s m, hL.into s m hm⟩, (pos s m x hm hmi hx).1⟩
  have hpre : IsPreconnected (Ioo (ℓ i 0) (ℓ i 1)) := isPreconnected_Ioo
  obtain ⟨s₀, m₀, x₀, hm₀, hmi₀, hx₀, -⟩ := time_cover hd e hc (u := 1 / 2) ⟨by norm_num, by norm_num⟩
  have p₀ := pos s₀ m₀ x₀ hm₀ hmi₀ hx₀
  have hdisj : ∀ n ∈ I, ∀ n' ∈ I, ∀ y, y ∈ Ioo (a n) (b n) → y ∈ Ioo (a n') (b n') → n = n' := fun n hn n' hn' y hy hy' => by
    by_contra hne
    exact disjoint_left.1 (hL.disj hn hn' hne) hy hy'
  have hsub : Ioo (ℓ i 0) (ℓ i 1) ⊆ Ioo (a (t s₀ m₀)) (b (t s₀ m₀)) := by
    refine hpre.subset_left_of_subset_union (v := ⋃ n : {n : I // n.1 ≠ t s₀ m₀}, Ioo (a n.1) (b n.1)) isOpen_Ioo
      (isOpen_iUnion fun _ => isOpen_Ioo) ?_ ?_ ⟨_, p₀.2, p₀.1⟩
    · refine disjoint_left.2 fun y hy hy' => ?_
      obtain ⟨n, hn⟩ := mem_iUnion.1 hy'
      exact n.2 (hdisj _ n.1.2 _ (hL.into s₀ m₀ hm₀) y hn hy)
    · intro y hy
      obtain ⟨n, hn⟩ := mem_iUnion.1 (cover hy)
      by_cases h : n.1 = t s₀ m₀
      · exact Or.inl (h ▸ hn)
      · exact Or.inr (mem_iUnion.2 ⟨⟨n, h⟩, hn⟩)
  refine ⟨t s₀ m₀, hL.into s₀ m₀ hm₀, hsub, fun s m hm hmi => ?_⟩
  have h1 := pos s m 1 hm hmi one_pos
  exact hdisj _ (hL.into s m hm) _ (hL.into s₀ m₀ hm₀) _ h1.1 (hsub h1.2)

end MoT.S15B51
