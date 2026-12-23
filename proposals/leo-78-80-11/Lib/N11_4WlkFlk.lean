import IGBlueprint.Lib.N11_4WlkFlkSet

/-!
# Node 11.4, the departure of a walk: `WalkFlankStep`

The flank on the side `s.opp` uses the middle label. In the coordinates of the box of the walk it is a path `F` from the
end; `shiftH J ∘ F` is the same path in the coordinates of the middle, where it is a `FlankPath`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint
namespace Lib.N11_4Wlk

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Rdg
  IGBlueprint.Lib.N11_4Rfl IGBlueprint.Lib.N11_4Rdn

local notation "I" => unitInterval

variable {J : Junction} {s : Side} {x : DepChord}

/-- The flank with the middle label, from the end, in the coordinates of the box. -/
def wF (J : Junction) (s : Side) (x : DepChord) : ℝ → Sph := fp (twin J s) (twinChord J x) s.opp

theorem wF_shift (J : Junction) (s : Side) (x : DepChord) :
    (fun u => shiftH J (wF J s x u)) = pth J.e (x.D + J.a * J.L) (x.c s.opp).run := by
  have h : (twin J s).deep (J.deep x.D) = J.deep x.D := by
    show J.deep x.D + ((max 0 0 : ℕ) : ℝ) * J.L = _
    rw [max_self, Nat.cast_zero, zero_mul, add_zero]
  funext u
  show shiftH J (pth J.e ((twin J s).deep (J.deep x.D)) (x.c s.opp).run u) = _
  rw [h]
  exact shift_zm J x.D _

theorem flk_wF (J : Junction) (s : Side) (x : DepChord) : flk (twin J s) (twinChord J x) s.opp = wF J s x '' I := by
  rw [flk_eq, image_congr fun q _ => twin_shift J s q, image_id']
  rfl

theorem walk_path (hJ : J.OK) {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ} (ok : x.OK J (.walk s) r N₀ B₀) :
    (x.c s.opp).Simple ∧ ∃ σ T, FlankPath (J.A.mid J.i) J.e J.L (J.midK J.i) (fun u => shiftH J (wF J s x u)) σ T := by
  have h0 := ok.flanks s.opp
  rw [show J.flank (.walk s) s.opp = some J.midPiece by cases s <;> simp [Junction.flank, Side.opp]] at h0
  obtain ⟨⟨u1, u2, u3⟩, h2⟩ := h0
  have e1 := N11_4ProtectedStroke.zoom_cancel_neg J.e (x.D + J.midPiece.off) (x.c s.opp)
  have u1' : halfChord (x.c s.opp) := e1 ▸ N6_5.halfChord_map_dilation u1 (Real.exp_pos _)
  have u2' : (x.c s.opp).Simple := e1 ▸ N11_4ProtectedStroke.simple_zoom J.e _ u2
  have hB := hJ.models.midBox J.i
  rw [wF_shift]
  exact ⟨u2', flankPath_of hJ.pos (hB.box ▸ hB.valid.1) (hJ.models.midThrough J.i).1
    (fun y hy => ((hJ.central.midCompact J.i).2 y hy).2.2.2.2.1) u1' u2' u3 h2⟩

/-- What the path does, in the coordinates of the box. -/
structure WalkPath (J : Junction) (F : ℝ → Sph) (σ : ℝ) : Prop where
  cont : ContinuousOn F I
  inj : InjOn F I
  half : ∀ u ∈ I, F u ∈ closure half
  start : F 0 = J.e.turn (pt 0)
  fin : F 1 = J.e.turn pole
  mem : σ ∈ I
  near : ∀ u ∈ Icc 0 σ, F u ∈ J.e.near (-(5 * J.L))
  tube : ∀ u ∈ Icc 0 σ, F u ∈ wP J
  core : ∀ u ∈ Icc σ 1, F u ∈ J.e.near (-(14 * J.L)) → F u ∈ wZ J ∧ F u ∈ wP J
  late : ∀ u ∈ I, ∀ v ∈ I, u ≤ v → F u ∉ J.e.near (-(12 * J.L)) → F v ∉ J.e.near (-(6 * J.L))

theorem walkPath (hJ : J.OK) {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ} (ok : x.OK J (.walk s) r N₀ B₀) :
    ∃ σ, WalkPath J (wF J s x) σ := by
  have hL := hJ.pos
  obtain ⟨l0, l1⟩ := lag_mem hJ
  obtain ⟨-, σ, T, P⟩ := walk_path hJ ok
  have hsI : σ ∈ I := ⟨P.s_mem.1, P.s_mem.2.trans P.t_mem.2⟩
  have hne : (J.midK J.i).Nonempty := ⟨_, P.arc⟩
  have hF : ContinuousOn (wF J s x) I := fp_cont _ _ _
  refine ⟨σ, hF, fun u hu v hv h => P.inj hu hv (congrArg (shiftH J) h), fun u hu => ?_, ?_, ?_, hsI,
    fun u hu => ?_, fun u hu => ?_, fun u hu hn => ?_, fun u hu v hv huv k k' => ?_⟩
  · have h1 := P.half u hu
    have h2 : (shiftH J) ⁻¹' closure half = closure half := by
      rw [(shiftH J).preimage_closure]
      congr 1
      ext q; exact shift_half J q
    exact h2 ▸ (show wF J s x u ∈ (shiftH J) ⁻¹' closure half from h1)
  · exact (shiftH J).injective (P.start.trans (shift_end J).symm)
  · refine (shiftH J).injective (P.fin.trans ?_)
    cases h : J.e
    · exact (dilationHomeo_pole _).symm
    · show exchange pole = shiftH J (exchange pole)
      rw [show exchange pole = pt 0 by rw [← N17_2Ends.exchange_pt_zero, N3_2.exchange_exchange]]
      exact (dilationHomeo_zero _).symm
  · exact near_mono (by linarith) ((shift_near J _ _).1 (P.near u hu))
  · obtain ⟨i, hi, h2⟩ := P.tube u hu
    refine Or.inr ⟨hne, Or.inl ?_⟩
    by_cases h3 : i + 1 < (J.A.mid J.i).broad.n
    · exact Or.inl (mem_biUnion h3 (subset_closure h2))
    · have h4 : i = (J.A.mid J.i).broad.n - 1 := by omega
      have h5 := (hJ.models.midThrough J.i).1.ends.2.2.1 ⟨h4 ▸ h2, P.half u ⟨hu.1, hu.2.trans hsI.2⟩⟩
      rw [show ((8 : ℝ) - 1) * J.L = 7 * J.L by ring] at h5
      exact Or.inr (subset_closure h5)
  · have h1 : shiftH J (wF J s x u) ∈ J.e.near (-(15 * J.L)) := (shift_near J _ _).2 (near_mono (by linarith) hn)
    have huT : u ≤ T := by
      by_contra k
      exact P.far u ⟨(not_le.1 k).le, hu.2⟩ h1
    have h2 : wF J s x u ∈ wZ J :=
      ⟨⟨_, P.arc, (seg_mem P.cont hsI P.t_mem P.s_mem.2).2 ⟨u, ⟨hu.1, huT⟩, rfl⟩⟩, subset_closure h1⟩
    exact ⟨h2, Or.inr ⟨hne, Or.inr h2⟩⟩
  · refine P.late u hu v hv huv (fun h => k ?_) ((shift_near J _ _).2 (near_mono (by linarith) k'))
    exact near_mono (by linarith) ((shift_near J _ _).1 h)

/-- **The flanks of a walk.** -/
theorem walk_flanks (hJ : J.OK) {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ} (ok : x.OK J (.walk s) r N₀ B₀) :
    Flanks (twin J s) (wP J) (wZ J) (twinChord J x) := by
  have hL := hJ.pos
  obtain ⟨σ, P⟩ := walkPath hJ ok
  set F := wF J s x with hFd
  obtain ⟨τ, hτ, hb, hl⟩ := bar_eq (twin J s) (twinChord J x) s.opp
  rw [image_congr fun q _ => twin_shift J s q, image_id'] at hb
  have hb : bar (twin J s) ((twinChord J x).key (twin J s)) s.opp = F '' Icc 0 τ := hb
  have hflk := flk_wF J s x
  have hτn : F τ ∉ J.e.near (-(20 * J.L)) := by
    rcases hτ.2.eq_or_lt with h | h
    · rw [h, P.fin]; exact other_not_near _ _
    · exact hl h
  have hτ0 : 0 < τ := by
    refine hτ.1.lt_of_ne fun h => hτn ?_
    rw [← h, P.start]; exact end_near _ _
  have hm : ∀ u ∈ I, τ * u ∈ I := fun u hu =>
    ⟨mul_nonneg hτ.1 hu.1, (mul_le_of_le_one_right hτ.1 hu.2).trans hτ.2⟩
  -- the side of the wall
  have hwall : flk (twin J s) (twinChord J x) s ∩ J.e.near (-(20 * J.L)) ⊆ closure s.physicalRay := by
    refine wall_flk (J := twin J s) (x := twinChord J x) ?_
    have h0 := ok.flanks s
    rw [show J.flank (.walk s) s = none by simp [Junction.flank]] at h0
    rw [twin_height]
    exact h0
  refine ⟨⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t => ?_⟩, fun t ht => ?_⟩
  · have hts : t = s := by
      by_contra k
      have h1 : t = s.opp := by cases s <;> cases t <;> simp_all [Side.opp]
      exact twin_shield J s (h1 ▸ ht)
    subst hts
    refine ⟨hwall, fun q hq => ?_⟩
    by_cases k : q ∈ J.e.near (-(19 * J.L))
    · exact Or.inl (hwall ⟨bar_sub _ _ _ hq, near_mono (by linarith) k⟩)
    · exact Or.inr k
  · rw [twin_value ht]
    refine ⟨(walk_path hJ ok).1, ?_, fun u => F (τ * u), P.cont.comp (by fun_prop) hm, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hflk]
      rintro _ ⟨u, hu, rfl⟩
      exact P.half u hu
    · exact fun u hu v hv h => mul_left_cancel₀ hτ0.ne' (P.inj (hm u hu) (hm v hv) h)
    · rw [hb]
      ext q
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨τ * u, ⟨mul_nonneg hτ.1 hu.1, mul_le_of_le_one_right hτ.1 hu.2⟩, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        refine ⟨u / τ, ⟨div_nonneg hu.1 hτ.1, (div_le_one hτ0).2 hu.2⟩, ?_⟩
        show F (τ * (u / τ)) = _
        rw [mul_div_cancel₀ _ hτ0.ne']
    · show F (τ * 0) = _
      rw [mul_zero]; exact P.start
    · show F (τ * 1) ∉ J.e.near (-(19 * J.L))
      rw [mul_one]
      exact not_near_mono (by linarith) hτn
    · exact fun u hu v hv huv k => P.late _ (hm u hu) _ (hm v hv) (mul_le_mul_of_nonneg_left huv hτ.1) k
  · rw [twin_value ht]
    refine ⟨bar_sub _ _ _, ?_⟩
    rw [hflk, hb]
    rintro _ ⟨⟨u, hu, rfl⟩, k⟩
    have h1 : τ ≤ u := by
      by_contra h
      exact k ⟨u, ⟨hu.1, (not_le.1 h).le⟩, rfl⟩
    exact P.late τ hτ u hu h1 (not_near_mono (by linarith) hτn)
  · rintro q ⟨hq, hn⟩
    by_cases hts : t = s
    · subst hts
      exact Or.inl (physicalRay_compl_half t (hwall ⟨hq, near_mono (show -(20 * J.L) ≤ -(14 * J.L) by linarith) hn⟩))
    · have h1 : t = s.opp := by cases s <;> cases t <;> simp_all [Side.opp]
      rw [h1, hflk] at hq
      obtain ⟨u, hu, rfl⟩ := hq
      rcases le_total u σ with h | h
      · exact P.tube u ⟨hu.1, h⟩
      · exact (P.core u ⟨h, hu.2⟩ hn).2
  · rw [twin_value ht]
    refine ⟨F, σ, τ, P.mem.1, ?_, hτ.2, P.cont, P.inj, hflk.symm, hb.symm, P.start, P.fin, P.near, fun u hu => ?_⟩
    · by_contra k
      exact hτn (near_mono (by linarith) (P.near τ ⟨hτ.1, (not_le.1 k).le⟩))
    · by_cases k : F u ∈ J.e.near (-(14 * J.L))
      · exact Or.inl (P.core u hu k).1
      · exact Or.inr k

/-- **W1.** -/
theorem walkFlankStep : WalkFlankStep := by
  intro J hJ s hs ⟨c, hc⟩
  obtain ⟨hy, hd, γ, hγ⟩ := walk_way hJ hs hc
  exact ⟨hd, wP J, wZ J, γ, walk_seat hJ hs hy, hγ, fun r N₀ B₀ x ok => walk_flanks hJ ok⟩

#print axioms walkFlankStep

end Lib.N11_4Wlk
end IGBlueprint
